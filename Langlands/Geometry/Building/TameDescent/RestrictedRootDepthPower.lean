import Langlands.Geometry.Building.TameDescent.FixedPointDoubleRootDepth
import Langlands.Geometry.Building.TorusRestrictedRootInvariance
import Langlands.Geometry.Building.TorusFiltration.QuotientDegreePower
import Langlands.Geometry.Building.UnramifiedFixedPointRootDescent
import Langlands.GroupScheme.Rational.RootSubgroupWeightCoordinates

/-! # Prime-to-residue-characteristic division in restricted root filtrations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.Geometry.Building

namespace Langlands.GroupScheme.RelativeRoot

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]

set_option maxHeartbeats 1000000 in
/-- With no higher roots, the root group is abelian. A cocharacter pairing
positively with its weight realizes a power of the degree by conjugation. -/
theorem comm_and_pow_eq_conj_of_noHigherRoots
    (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) {β : characterLattice S}
    (hβ : β ≠ 0) (hhigh : HasNoHigherRoots i β)
    (n : ℕ) (u : kˣ) (hu : (u : k) = n) :
    (∀ g h : rootGroupPoints i β, g * h = h * g) ∧
    ∃ (d : ℕ) (ν : cocharacterLattice S), 0 < d ∧
      ∀ g ∈ rootGroupPoints i β,
        let t := rationalPoints.map i (CocharacterUniformizer.cocharacterPoints k S ν u)
        t * g * t⁻¹ = g ^ (n ^ d) := by
  obtain ⟨U, j, hj, -, -, -⟩ := subgroup_has_smooth_closed_representative hS i β hβ
  obtain ⟨m, e, he⟩ := exists_weightVectorCoordinates_of_noHigherRoots hS i hβ hhigh hj
  let X := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let E : rootGroupPoints i β ≃* Multiplicative (Fin m → Γ(X.left, ⊤)) :=
    (hj.pointsEquiv X).symm.trans (e X)
  constructor
  · intro g h
    apply E.injective
    rw [map_mul, map_mul, mul_comm]
  obtain ⟨d, hd, ν, hν⟩ := hS.exists_pairing_eq_pos hβ
  refine ⟨d, ν, hd, ?_⟩
  let s := CocharacterUniformizer.cocharacterPoints k S ν u
  have hs : (Gm.pointsEquiv _ X (s ≫ (CommGroupScheme.groupHom β).hom.hom) : Γ(X.left, ⊤)) =
      (n ^ d : ℕ) := by
    apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
    rw [map_natCast]
    change (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm β) s : k) = _
    rw [CocharacterUniformizer.rationalCharacterEval_cocharacterPoints, hν, zpow_natCast,
      Units.val_pow_eq_pow_val, hu, Nat.cast_pow]
  intro g hg
  change g ∈ (subgroup i β).carrier X at hg
  rw [← hj.2] at hg
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  have hx : (subgroupAction i β j hj).act s x = x ^ (n ^ d) := by
    apply (e X).injective
    apply Multiplicative.toAdd.injective
    rw [he.2, hs, map_pow, toAdd_pow]
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have heq := subgroupAction_act_comp i β j hj s x
  rw [hx] at heq
  change rationalPoints.map j (x ^ (n ^ d)) = _ at heq
  rw [map_pow] at heq
  exact heq.symm

end Langlands.GroupScheme.RelativeRoot

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}

set_option maxHeartbeats 1000000 in
private theorem conj_mem_torusRestrictedDepthFiltration (B : BuildingData F H)
    (y : B.Apartment) (q : S ⟶ B.S) (β : characterLattice S) (d : DepthIndex)
    {z : rationalPoints B.centralizer.Z}
    (hz : z ∈ characterValuationKernel (valuation F) B.centralizer.Z)
    {g : rationalPoints H} (hg : g ∈ B.apartment.torusRestrictedDepthFiltration y q β d) :
    rationalPoints.map B.centralizer.j z * g * (rationalPoints.map B.centralizer.j z)⁻¹ ∈
      B.apartment.torusRestrictedDepthFiltration y q β d := by
  have hord (r : ℝ) (hg : g ∈ torusRestrictedRootDepthSubgroup y.isValuation q β r) := by
    have hz' := (characterValuationKernel (valuation F) B.centralizer.Z).inv_mem hz
    have hm := torusRestrictedRootDepthSubgroup_conj_mem_of_mem_characterValuationKernel
      (valuation F) B.centralizer.j B.centralizer.s B.centralizer.bijective
      B.centralizer.isRepresentedBy y.isValuation (B.isOmegaCompatible y.val y.mem) hz' q β r hg
    simpa only [map_inv, inv_inv] using hm
  induction d using DepthIndex.ind with
  | ord r =>
    rw [KPApartmentData.torusRestrictedDepthFiltration_ord] at hg ⊢
    exact hord r hg
  | strict r =>
    rw [KPApartmentData.torusRestrictedDepthFiltration_strict] at hg ⊢
    let : Nonempty (Set.Ioi r) := ⟨⟨r + 1, show r < r + 1 by linarith⟩⟩
    have hdir := B.apartment.torusRestrictedRootDepthSubgroup_directed y q β r
    rw [Subgroup.mem_iSup_of_directed hdir] at hg ⊢
    obtain ⟨s, hs⟩ := hg
    exact ⟨s, hord s hs⟩
  | top =>
    rw [KPApartmentData.torusRestrictedDepthFiltration_top] at hg ⊢
    rw [Subgroup.mem_bot.mp hg, mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _

/-- The weighted depth group of a nonzero restricted character with no
higher roots is abelian and uniquely divisible by degrees prime to `p`. -/
def RestrictedRootDepthPrimeToPStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom H.X.hom]
    (B : BuildingData F H) (S : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    (q : S ⟶ B.S), IsSplitTorus S.toGrp →
    ∀ β : characterLattice S, β ≠ 0 →
      RelativeRoot.HasNoHigherRoots (CommGroupScheme.groupHom q ≫ B.i) β →
    ∀ (y : B.Apartment) (d : DepthIndex) (n : ℕ), ¬ ringChar 𝓀[F] ∣ n →
      let W := B.apartment.torusRestrictedDepthFiltration y q β d
      (∀ g h : W, g * h = h * g) ∧ Function.Bijective (fun g : W => g ^ n)

set_option maxHeartbeats 1500000 in
theorem restrictedRootDepthPrimeToP : RestrictedRootDepthPrimeToPStatement.{u} := by
  intro F _ _ _ _ H _ B S q hS β hβ hhigh y d n hn
  let i := CommGroupScheme.groupHom q ≫ B.i
  let W := B.apartment.torusRestrictedDepthFiltration y q β d
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hW : W ≤ rootGroupPoints i β :=
    B.apartment.torusRestrictedDepthFiltration_le_rootGroupPoints y q β
      hS B.isMaximalSplitTorus.isSplitSubtorus.1 hβ d
  have hunit : IsUnit (n : (valuation F).valuationSubring) := by
    rw [valuationSubring_eq]
    apply isUnit_natCast_fixedFieldIntegers_of_coprime F n
    let : Algebra 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
      (residueToFixedField F).toAlgebra
    rw [← Algebra.ringChar_eq 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F))]
    exact ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mpr hn).symm
  let u := Units.map (valuation F).valuationSubring.subtype.toMonoidHom hunit.unit
  have hu : (u : UnramifiedClosure F) = n := by
    change (valuation F).valuationSubring.subtype hunit.unit = n
    rw [hunit.unit_spec, map_natCast]
  have huval : valuation F (u : UnramifiedClosure F) = 1 := by
    rw [← Valuation.mem_unitGroup_iff]
    exact ((valuation F).valuationSubring.unitGroupMulEquiv.symm hunit.unit).property
  obtain ⟨hcomm, e, ν, he, hpow⟩ := RelativeRoot.comm_and_pow_eq_conj_of_noHigherRoots
    i hS hβ hhigh n u hu
  refine ⟨?_, ?_⟩
  · intro g h
    apply Subtype.ext
    exact congrArg (fun v : rootGroupPoints i β => (v : rationalPoints H))
      (hcomm ⟨g, hW g.property⟩ ⟨h, hW h.property⟩)
  let s := CocharacterUniformizer.cocharacterPoints (UnramifiedClosure F) S ν u
  let t := rationalPoints.map i s
  let z := rationalPoints.map (CommGroupScheme.groupHom q ≫ B.centralizer.s) s
  have hz : z ∈ characterValuationKernel (valuation F) B.centralizer.Z :=
    IntegerValuation.map_mem_characterValuationKernel _ _
      (cocharacterPoints_mem_characterValuationKernel_of_eq_one S (valuation F) huval ν)
  have hzt : rationalPoints.map B.centralizer.j z = t := by
    change rationalPoints.map B.centralizer.j
      (rationalPoints.map (CommGroupScheme.groupHom q ≫ B.centralizer.s) s) =
      rationalPoints.map (CommGroupScheme.groupHom q ≫ B.i) s
    rw [← rationalPoints.map_comp_apply, Category.assoc, B.centralizer.comp_eq]
  have hpower (g : W) : t * (g : rationalPoints H) * t⁻¹ = (g : rationalPoints H) ^ (n ^ e) :=
    hpow g (hW g.property)
  obtain ⟨m, hm⟩ := dvd_pow_self n (Nat.ne_of_gt he)
  constructor
  · intro g h hgh
    apply Subtype.ext
    have hgh' : (g : rationalPoints H) ^ n = (h : rationalPoints H) ^ n :=
      congrArg Subtype.val hgh
    have heq : t * (g : rationalPoints H) * t⁻¹ = t * (h : rationalPoints H) * t⁻¹ := by
      rw [hpower, hpower, hm, pow_mul, pow_mul, hgh']
    exact mul_left_cancel (mul_right_cancel heq)
  · intro g
    have hginv : t⁻¹ * (g : rationalPoints H) * t ∈ W := by
      have := conj_mem_torusRestrictedDepthFiltration B y q β d
        ((characterValuationKernel (valuation F) B.centralizer.Z).inv_mem hz) g.property
      simpa only [map_inv, inv_inv, hzt] using this
    let g' : W := ⟨t⁻¹ * (g : rationalPoints H) * t, hginv⟩
    refine ⟨g' ^ m, ?_⟩
    apply Subtype.ext
    change ((g' : rationalPoints H) ^ m) ^ n = g.val
    rw [← pow_mul, Nat.mul_comm m n, ← hm, ← hpower]
    change t * (t⁻¹ * (g : rationalPoints H) * t) * t⁻¹ = g.val
    group

end Langlands.Geometry.Building.MaximalUnramified
