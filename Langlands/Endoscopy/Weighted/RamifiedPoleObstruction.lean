import Langlands.Endoscopy.Weighted.InertiaDefectPower
import Langlands.Endoscopy.Weighted.PairDefectAction
import Langlands.Endoscopy.Weighted.ScalarChartPoints
import Langlands.Endoscopy.Weighted.UnramifiedCoroot
import Langlands.Endoscopy.Weighted.RamifiedRootLattice
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Reductive.RootDatumWeylLift

/-! # Inertia obstructs integral diagonalization at a simple discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.TorusPointsTensorGalois LocalGalois.Separable Ngo RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie Classical
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F

namespace GeometricLie
attribute [local instance] GeometricLie.normed

/-- An element with power decay cannot interchange two distinct points
by conjugation when the exponent is odd. -/
theorem PowerDecay.conj_eq {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {p : ℕ} (hp : Odd p) {d x y : Points Ω G} (hd : PowerDecay p d)
    (hx : d * x * d⁻¹ = y) (hy : d * y * d⁻¹ = x) : y = x := by
  let : TopologicalSpace (Points Ω G) := G.affinePointsTopologicalSpace _
  let : IsTopologicalGroup (Points Ω G) := G.affinePointsIsTopologicalGroup _
  let : T2Space (Points Ω G) := G.affinePointsT2Space _
  have hs : d ^ 2 ∈ Subgroup.centralizer ({x} : Set (Points Ω G)) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← mul_inv_eq_iff_eq_mul]
    calc
      d ^ 2 * x * (d ^ 2)⁻¹ = d * (d * x * d⁻¹) * d⁻¹ := by
        rw [pow_two, mul_inv_rev]
        simp only [mul_assoc]
      _ = x := by rw [hx, hy]
  have he := hd.mem_of_sq_mem hp _ (Set.isClosed_centralizer _) hs
  rw [Subgroup.mem_centralizer_singleton_iff] at he
  rw [← hx, he, mul_inv_cancel_right]

end GeometricLie

namespace LocalLevi
attribute [local instance] Facet.affineBaseChange
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    {m : Points (SeparableClosure F) C.M} {σ : Gal(SeparableClosure F/F)}
local notation "pin" => C.P.toSplitPinning
local notation "R" => C.P.toSplitPinning.rootDatum

namespace DefectAction
variable (W : C.DefectAction Z m σ)

/-- Conjugation by the defect sends a coroot to the coroot at its Weyl image. -/
theorem coroot (a : (pin).rootIndex) :
    cocharacterLattice.congr W.iso ((R).coroot a) = (R).coroot (W.weyl.val.indexEquiv a) := by
  apply (R).flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  obtain ⟨χ, rfl⟩ := W.weyl.val.weightEquiv.surjective χ
  change (R).toLinearMap (W.weyl.val.weightEquiv χ) _ = (R).toLinearMap (W.weyl.val.weightEquiv χ) _
  rw [RootPairing.Equiv.toLinearMap_weightEquiv W.weyl.val χ ((R).coroot _)]
  have hw : W.weyl.val.weightEquiv χ = W.iso.inv ≫ χ := W.weight χ
  rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
    _root_.Equiv.symm_apply_apply, hw, (pin).isRootDatum.1, cocharacterLattice.congr_apply,
    latticePairing_comp_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]

open private LocalLevi.ToralModel.fixed_index from Langlands.Endoscopy.Weighted.UnramifiedRootLift

theorem reverse_coroot {z : RegularCartan (pin)} {a : (pin).rootIndex} {d : Ω}
    (he : z.x = C.L.coordinates Z) (ha : C.PositiveException z d a)
    (hσ : σ ∈ separableInertia F) (hn : σ d ≠ d) :
    cocharacterLattice.congr W.iso ((R).coroot a) = -(R).coroot a := by
  have hn' : σ (z.value a : Ω) ≠ (z.value a : Ω) := by
    rcases ha.value with hv | hv
    · rwa [hv]
    · rwa [hv, map_neg, ne_eq, neg_inj]
  have h := W.exceptional_image he ha
  rw [ite_eq_right hn', correctedPermutation, Equiv.trans_apply,
    LocalLevi.ToralModel.fixed_index (C := C) (π.inertia hσ)] at h
  rw [W.coroot, h, (R).coroot_reflectionPerm, (R).coreflection_apply_self]

theorem not_powerDecay (p : ℕ) (hp : Odd p) (a : (pin).rootIndex)
    (ha : cocharacterLattice.congr W.iso ((R).coroot a) = -(R).coroot a) :
    ¬PowerDecay p (m * (σ • m)⁻¹) := by
  intro hd
  have hc : ConjugatesTori Ω C.P.inclusion C.P.inclusion (m * (σ • m)⁻¹) W.iso :=
    W.normalizes.symm
  have h (u : Ωˣ) : ScalarPoints.atUnit F Ω C.P.torus (-(R).coroot a) u =
      ScalarPoints.atUnit F Ω C.P.torus ((R).coroot a) u := by
    have h₁ := hc.atUnit ((R).coroot a) u
    have h₂ := hc.atUnit (-(R).coroot a) u
    erw [ha] at h₁
    erw [map_neg, ha, neg_neg] at h₂
    exact C.geometric_torus_injective (hd.conj_eq hp h₁.symm h₂.symm)
  let := LocalGalois.localNormedField F
  have hh := ScalarPoints.pairing_of_atUnit (T := C.P.torus) F
    (fun u => h (Units.map (algebraMap F Ω).toMonoidHom u)) ((R).root a)
  erw [map_neg, ← (pin).isRootDatum.1, (R).root_coroot_two] at hh
  norm_num at hh

end DefectAction

namespace ToralModel
variable (A : C.ToralModel) {x : Space C.M}

/-- Geometric diagonalizers in the integral subgroup of the Levi model. -/
def modelDiagonalizers (x : Space C.M) (Z : ToralPoint D Ω) : Set (Points Ω C.M) :=
  {g | C.Diagonalizes x Z g ∧ g ∈ modelPoints A.levi}

/-- Inertia reverses a coroot, excluding every integral diagonalizer. -/
theorem modelDiagonalizers_empty (p : ℕ) [Fact p.Prime] [CharP F p]
    (hr : ToralRegular Z) {i : D.I} (ht : ToralPoint.OnePair F Z S i (1/2))
    {z : RegularCartan (pin)} {a : (pin).rootIndex} (he : z.x = C.L.coordinates Z)
    (ha : C.PositiveException z (Z (D.datum.root i)) a) : A.modelDiagonalizers x Z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro m ⟨hm, hi⟩
  obtain ⟨σ, hσ, hn⟩ := ht.moved
  obtain ⟨W⟩ := hm.defectAction hr σ
  have hp : Odd p := (Fact.out : p.Prime).odd_of_ne_two fun h => by
    have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
    exact PinnedOrbit.two_ne_zero C.weylM a (by simpa [h] using CharP.cast_eq_zero Ω p)
  exact W.not_powerDecay p hp a (W.reverse_coroot he ha hσ hn)
    (powerDecay_inertia_defect A.levi p σ hσ hi)

open GroupScheme.GaloisPointComparison MulAction
open scoped GroupScheme.Lie.FieldLie RationalLie

private local instance stageAffine {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom (baseChanged F E C.M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F E)))

variable {A} {Q : RamifiedRootStage F} {g : rationalPoints (baseChanged F Q.K C.M)}
local notation "j₀" => _root_.CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap F Q.K))
  C.P.inclusion

theorem diagonalizes_remove_torus (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hr : ToralRegular Z) {t : rationalPoints (baseChanged F Q.K C.M)}
    (ht : t ∈ (rationalPoints.map (j₀)).range) :
    C.Diagonalizes x Z (towerPoint Ω C.M (t⁻¹ * g)) := by
  have he : t⁻¹ • (g • RationalLie.extend Q.K x) = g • RationalLie.extend Q.K x := by
    rw [← mem_stabilizer_iff, stabilizer_eq_elementCentralizer, ← (hg.centralizer hr).2,
      SubgroupFunctor.mem_range]
    exact inv_mem ht
  apply diagonalizes_iff.mpr
  change towerPoint Ω C.M (t⁻¹ * g) • (GeometricLie.extend Ω C.M x).val = _
  rw [← towerImage_smul, mul_smul, he, towerImage_smul]
  exact diagonalizes_iff.mp hg

/-- At an exceptional pair of order one half the residue parameter cannot vanish.
Thus every integral source gives an actual pole of stage order minus one. -/
theorem RamifiedPoleTarget.decompose_pole (p : ℕ) [Fact p.Prime] [CharP F p]
    {i : D.I} (ht : ToralPoint.OnePair F Z S i (1/2))
    {z : RegularCartan (pin)} {a : (pin).rootIndex} (he : z.x = C.L.coordinates Z)
    (ha : C.PositiveException z (Z (D.datum.root i)) a)
    (D₀ : A.RamifiedPoleTarget x Z a (towerPoint Ω C.M g))
    (h : C.Integral) (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    (hs : IsSplitTorus (baseChanged F Q.K C.P.torus.toGrp))
    (r : KostantRootMaps (pin) (fun _ => 1))
    (N : KostantRootMaps.RootLift (pin) A.fixedIntegral a)
    (hx : x ∈ RationalLie.lattice A.levi) :
    ∃ t ∈ (rationalPoints.map (j₀)).range, ∃ s : Q.Kˣ,
      (Plancherel.fieldOrderUnits Q.K s).toAdd = -1 ∧
      (t * A.upperAt r N hQ s)⁻¹ * g ∈ (A.levi.baseChangeValued Q.K).integralPoints := by
  obtain ⟨t, ht', k, hk⟩ := D₀.decompose h hQ hs r N hx
  have hn : k ≠ 0 := by
    rintro rfl
    have hu := A.upperAt_sub r N hQ 0 0
    rw [sub_self, inv_mul_cancel] at hu
    rw [poleLift_zero, ← hu, mul_one, ← towerPoint_ramified_integral_iff] at hk
    have hm : towerPoint Ω C.M (t⁻¹ * g) ∈ A.modelDiagonalizers x Z :=
      ⟨diagonalizes_remove_torus D₀.diagonal D₀.regular ht', hk⟩
    rw [A.modelDiagonalizers_empty p D₀.regular ht he ha] at hm
    exact hm
  obtain ⟨s, hs', ho⟩ := poleLift_ne_zero hn
  exact ⟨t, ht', s, ho, by rwa [hs']⟩

end ToralModel
end LocalLevi
end Langlands.Endoscopy.Weighted
