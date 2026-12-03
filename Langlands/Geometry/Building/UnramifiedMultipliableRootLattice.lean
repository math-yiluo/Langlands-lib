import Langlands.Geometry.Building.UnramifiedRootVectorLattice
import Langlands.Geometry.Building.HeisenbergIntegralLie
import Langlands.Geometry.Building.HeisenbergLieWeights
import Langlands.Geometry.Building.IntegerValuationChamberBounded
import Langlands.Geometry.Building.SpecialTorusIntegralModelReduction
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.Rational.RootHeisenbergUnitaryChartForm

/-! # The tangent lattice of a multipliable root block -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- A chosen integral cocharacter pairing to two with the doubled root and hence to one with
the original root. -/
def multipliableRootCocharacter (B : IntegerValuationBuildingData v G) (a : relativeRoots B.i)
    (h₂ : 2 • a.val ∈ relativeRoots B.i) : cocharacterLattice B.S :=
  letI : Smooth G.X.hom := B.isConnectedReductive.smooth
  B.hasOppositeFactorPairs.rootCoroot B.i B.isMaximalSplitTorus.1.1 ⟨2 • a.val, h₂⟩

@[simp] theorem pairing_multipliableRootCocharacter (B : IntegerValuationBuildingData v G)
    (a : relativeRoots B.i) (h₂ : 2 • a.val ∈ relativeRoots B.i) :
    latticePairing B.S a.val (B.multipliableRootCocharacter a h₂) = 1 := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have h := B.hasOppositeFactorPairs.rootCoroot_pairing B.i B.isMaximalSplitTorus.1.1
    ⟨2 • a.val, h₂⟩
  change latticePairing B.S (2 • a.val) (B.multipliableRootCocharacter a h₂) = 2 at h
  rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
  push_cast at h
  omega

/-- Inside the doubled root group, depth `t` for the first root is depth `2t` for its double. -/
theorem mem_doubleFiltration_of_mem_filtration (B : IntegerValuationBuildingData v G)
    (a : relativeRoots B.i) (h₂ : 2 • a.val ∈ relativeRoots B.i) (x : B.Apartment)
    {t : ℝ} {g : rationalPoints G} (hg : g ∈ B.filtration x a.val t)
    (h₂g : g ∈ rootGroupPoints B.i (2 • a.val)) :
    g ∈ B.filtration x (2 • a.val) (2 * t) := by
  refine KPApartmentData.mem_filtration.mpr ⟨h₂g, ?_⟩
  rw [x.isValuation.double a.val a.property h₂ g h₂g, two_mul, WithTop.coe_add, two_nsmul]
  exact add_le_add (KPApartmentData.mem_filtration.mp hg).2
    (KPApartmentData.mem_filtration.mp hg).2

/-- At nonnegative constant depth, the intersection of the root block with the doubled
root group is its doubled-root factor. -/
theorem mem_filtrationBlock_of_mem_double_iff (B : IntegerValuationBuildingData v G)
    (a : relativeRoots B.i) (h₂ : 2 • a.val ∈ relativeRoots B.i)
    (x : B.Apartment) (t : ℝ) (ht : 0 ≤ t) (g : rationalPoints G)
    (hg : g ∈ rootGroupPoints B.i (2 • a.val)) :
    g ∈ B.apartment.filtrationBlock x (fun _ => t) a.val ↔
      g ∈ B.filtration x (2 • a.val) t := by
  rw [KPApartmentData.mem_filtrationBlock, B.apartment.doubleFiltration_of_mem x a.val t h₂]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    have huw : u ∈ rootGroupPoints B.i (2 • a.val) := by
      have h := (rootGroupPoints B.i (2 • a.val)).mul_mem hg
        ((rootGroupPoints B.i (2 • a.val)).inv_mem (B.filtration_le_rootGroup x _ _ hw))
      simpa only [mul_inv_cancel_right] using h
    have hu₂ := B.mem_doubleFiltration_of_mem_filtration a h₂ x hu huw
    exact (B.filtration x (2 • a.val) t).mul_mem
      (B.apartment.filtration_antitone x _ (show t ≤ 2 * t by linarith) hu₂) hw
  · intro hm
    exact ⟨1, Subgroup.one_mem _, g, hm, one_mul g⟩

/-- The valuation of a conjugate of a root point is obtained by adding the order of the
root character of the acting torus point. -/
private theorem conjugate_mem_filtration (B : IntegerValuationBuildingData v G)
    (x : B.Apartment) (a : relativeRoots B.i) (s : rationalPoints B.S.toGrp)
    {g : rationalPoints G} (hg : g ∈ rootGroupPoints B.i a.val) {t : ℝ}
    (hval : (t : WithTop ℝ) ≤ x.val a.val g +
      (IntegerValuation.order v (rationalCharacterEval
        ((rationalCharacters.equivCharacterLattice B.S).symm a.val) s) : WithTop ℝ)) :
    rationalPoints.map B.i s * g * (rationalPoints.map B.i s)⁻¹ ∈ B.filtration x a.val t := by
  refine KPApartmentData.mem_filtration.mpr ⟨?_, ?_⟩
  · have h := subgroup_isStable B.i a.val (Over.mk (𝟙 _)) s g hg
    change _ ∈ (subgroup B.i a.val).carrier (Over.mk (𝟙 _))
    simpa only [AutomorphicAction.conjugation_act, ← rationalPoints.map_apply] using h
  · have h := x.isSplitTorusCompatible a.val a.property s⁻¹ g hg
    simp only [map_inv, inv_inv, IntegerValuation.order, toAdd_inv, Int.cast_neg, neg_neg] at h
    exact h.trans_ge hval

end IntegerValuationBuildingData

section HeisenbergPoints

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e₂ : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he₂ : IsNaturalVectorCoordinates e₂)
    (hb : IsBilinearVectorPairing e e₂ N.cocycle)

private theorem map_inclusion (w : rationalPoints U₂) :
    rationalPoints.map j (rationalPoints.map N.inclusion w) = rationalPoints.map j₂ w := by
  simp only [rationalPoints.map_apply, Category.assoc, N.inclusion_comp_hom]

include he he₂ hb in
private theorem exists_eq_inclusion_of_ratVec_zero (g : rationalPoints U)
    (hg : ratVec he he₂ hb g = 0) : ∃ w : rationalPoints U₂, g = rationalPoints.map N.inclusion w := by
  let p := (N.chartEquiv he he₂ hb (Over.mk (𝟙 _))).symm g
  let w := (e₂ (Over.mk (𝟙 _))).symm (Multiplicative.ofAdd p.center)
  have hv : p.vec = 0 := by
    funext l
    apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
    exact (congrFun hg l).trans (map_zero _).symm
  refine ⟨w, ?_⟩
  change g = w ≫ N.inclusion.hom.hom
  rw [← chartEquiv_zero_vec he he₂ hb]
  have hw : (e₂ (Over.mk (𝟙 _)) w).toAdd = p.center := by
    rw [show w = (e₂ (Over.mk (𝟙 _))).symm (Multiplicative.ofAdd p.center) from rfl,
      MulEquiv.apply_symm_apply, toAdd_ofAdd]
  rw [hw]
  have hp : (⟨0, p.center⟩ : VectorBilinearCoordinate.Coordinates (N.chartCoeff _)) = p :=
    VectorBilinearCoordinate.Coordinates.ext hv.symm rfl
  rw [hp, MulEquiv.apply_symm_apply]

end HeisenbergPoints

section Scaling

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G) {a : relativeRoots B.i}
    (h₂ : 2 • a.val ∈ relativeRoots B.i)
    {j : U ⟶ G} {hj : (subgroup B.i a.val).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup B.i (2 • a.val)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing B.i a.val hj hj₂} {N : HeisenbergNormalForm C}
    {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e₂ : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates C.action a.val e)
    (he₂ : IsWeightVectorCoordinates (subgroupAction B.i (2 • a.val) j₂ hj₂) (2 • a.val) e₂)
    (hb : IsBilinearVectorPairing e e₂ N.cocycle)
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]
    (M : IntegralModel R k U) (x : B.Apartment) (t : ℝ)
    (hpts : (M.integralPoints.map (rationalPoints.map j) : Set (rationalPoints G)) =
      B.apartment.filtrationBlock x (fun _ => t) a.val)

include hj hpts in
private theorem mem_blockModel_iff (g : rationalPoints U) :
    g ∈ M.integralPoints ↔
      rationalPoints.map j g ∈ B.apartment.filtrationBlock x (fun _ => t) a.val := by
  have : Mono j.hom.hom := hj.1
  have hmap : Function.Injective (rationalPoints.map j) :=
    fun _ _ h => (cancel_mono j.hom.hom).mp h
  rw [← hpts, SetLike.mem_coe, Subgroup.mem_map_iff_mem hmap]

include h₂ hpts in
private theorem blockModel_unitScalings
    (hunit : ∀ u : Rˣ, IntegerValuation.order v (Units.map (algebraMap R k).toMonoidHom u) = 0) :
    HasIntegralUnitScalings he.1 he₂.1 hb M := by
  intro u g hg
  let c := Units.map (algebraMap R k).toMonoidHom u
  let s := CocharacterUniformizer.cocharacterPoints k B.S (B.multipliableRootCocharacter a h₂) c
  have hs : rationalCharacterEval ((rationalCharacters.equivCharacterLattice B.S).symm a.val) s = c :=
    by rw [CocharacterUniformizer.rationalCharacterEval_cocharacterPoints,
      B.pairing_multipliableRootCocharacter, zpow_one]
  let g' := (subgroupAction B.i a.val j hj).act s g
  refine ⟨g', ?_, by rw [ratVec_act he.1 he₂.1 hb he he₂, hs]; rfl,
    by rw [ratCenter_act he he₂ hb, hs]; rfl⟩
  have h₁ : IntegerValuation.order v
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice B.S).symm a.val) s) = 0 :=
    hs ▸ hunit u
  have h₂' : IntegerValuation.order v
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice B.S).symm (2 • a.val)) s) = 0 := by
    rw [rationalCharacterEval_two_nsmul, ← zpow_natCast,
      IntegerValuationBuildingData.order_zpow, h₁, mul_zero]
  apply (mem_blockModel_iff B (hj := hj) M x t hpts g').mpr
  have hg₀ := (mem_blockModel_iff B (hj := hj) M x t hpts g).mp hg
  rw [KPApartmentData.mem_filtrationBlock, B.apartment.doubleFiltration_of_mem x a.val t h₂]
    at hg₀ ⊢
  obtain ⟨p, hp, w, hw, hprod⟩ := hg₀
  let z := rationalPoints.map B.i s
  refine ⟨z * p * z⁻¹, ?_, z * w * z⁻¹, ?_, ?_⟩
  · apply B.conjugate_mem_filtration x a s (B.filtration_le_rootGroup x _ _ hp)
    simpa only [h₁, WithTop.coe_zero, add_zero] using (KPApartmentData.mem_filtration.mp hp).2
  · apply B.conjugate_mem_filtration x ⟨2 • a.val, h₂⟩ s (B.filtration_le_rootGroup x _ _ hw)
    simpa only [h₂', WithTop.coe_zero, add_zero] using (KPApartmentData.mem_filtration.mp hw).2
  · have hg' : rationalPoints.map j g' = z * rationalPoints.map j g * z⁻¹ :=
      subgroupAction_act_comp B.i a.val j hj s g
    rw [hg', ← hprod]
    group

include h₂ hpts in
private theorem blockModel_scaledVector
    (π : kˣ) (hπ : IntegerValuation.order v π = 1) (w : Fin d → k) :
    ∃ c : kˣ, ∃ g ∈ M.integralPoints, ratVec he.1 he₂.1 hb g = (c : k) • w := by
  obtain ⟨g, hg, _⟩ := exists_ratVec_ratCenter he.1 he₂.1 hb w 0
  have hval : ∃ n : ℤ, (t : WithTop ℝ) ≤ x.val a.val (rationalPoints.map j g) + (n : ℝ) := by
    generalize x.val a.val (rationalPoints.map j g) = w'
    induction w' using WithTop.recTopCoe with
    | top => exact ⟨0, by simp⟩
    | coe r =>
      obtain ⟨n, hn⟩ := exists_int_ge (t - r)
      refine ⟨n, ?_⟩
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  obtain ⟨n, hn⟩ := hval
  let c := π ^ n
  let s := CocharacterUniformizer.cocharacterPoints k B.S (B.multipliableRootCocharacter a h₂) c
  have hs : rationalCharacterEval ((rationalCharacters.equivCharacterLattice B.S).symm a.val) s = c :=
    by rw [CocharacterUniformizer.rationalCharacterEval_cocharacterPoints,
      B.pairing_multipliableRootCocharacter, zpow_one]
  let g' := (subgroupAction B.i a.val j hj).act s g
  refine ⟨c, g', ?_, by rw [ratVec_act he.1 he₂.1 hb he he₂, hs, hg]⟩
  apply (mem_blockModel_iff B (hj := hj) M x t hpts g').mpr
  rw [KPApartmentData.mem_filtrationBlock]
  refine ⟨_, ?_, 1, Subgroup.one_mem _, mul_one _⟩
  rw [show rationalPoints.map j g' = _ from subgroupAction_act_comp B.i a.val j hj s g]
  apply B.conjugate_mem_filtration x a s (hj.pointsEquiv _ g).property
  rw [hs, IntegerValuationBuildingData.order_zpow, hπ, mul_one]
  exact hn

end Scaling

set_option maxHeartbeats 3200000 in
/-- The Lie lattice of a smooth multipliable block model maps to the sum of the intrinsic
vectors of the ordinary depth subgroup in the quotient and of the doubled depth subgroup
in the center. -/
private theorem mem_map_lieLattice_iff_multipliableRoot_of_chart
    {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]
    [IsDiscreteValuationRing R] [Infinite (IsLocalRing.ResidueField R)]
    {H U U₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    [Smooth H.X.hom] [IsAffineHom U.X.hom] [IsAffineHom U₂.X.hom]
    (B : IntegerValuationBuildingData v H) (a : relativeRoots B.i)
    (h₂ : 2 • a.val ∈ relativeRoots B.i)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a.val ∉ relativeRoots B.i)
    {j : U ⟶ H} {j₂ : U₂ ⟶ H} (hj : (subgroup B.i a.val).IsRepresentedBy j)
    (hj₂ : (subgroup B.i (2 • a.val)).IsRepresentedBy j₂)
    (C : DoubleRootCommutatorPairing B.i a.val hj hj₂) [IsAffineHom C.V.X.hom]
    (x : B.Apartment) (t : ℝ≥0) (M : IntegralModel R k U) (hM : M.IsSmooth)
    (hpts : (M.integralPoints.map (rationalPoints.map j) : Set (rationalPoints H)) =
      B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.val)
    {D : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e₂ : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates C.action a.val e)
    (he₂ : IsWeightVectorCoordinates (subgroupAction B.i (2 • a.val) j₂ hj₂) (2 • a.val) e₂)
    (hb : IsBilinearVectorPairing e e₂ D.cocycle)
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := k))
    (hunit : ∀ u : Rˣ, IntegerValuation.order v (Units.map (algebraMap R k).toMonoidHom u) = 0)
    (π : kˣ) (hπ : IntegerValuation.order v π = 1)
    (BW : (Matrix (Fin m) (Fin m) k)ˣ)
    (hBW : ∀ w : rationalPoints U₂,
      rationalPoints.map j₂ w ∈ B.filtration x (2 • a.val) t ↔
        ∃ b : Fin m → R, rationalCoordinateVector e₂ w =
          (BW : Matrix (Fin m) (Fin m) k) *ᵥ (algebraMap R k ∘ b))
    (X : GenericLie R H) :
    X ∈ M.lieLattice.map (GenericLie.map R j) ↔
      ∃ (g : rootGroupPoints B.i a.val), (g : rationalPoints H) ∈ B.filtration x a.val t ∧
      ∃ (w : rootGroupPoints B.i (2 • a.val)), (w : rationalPoints H) ∈
        B.filtration x (2 • a.val) t ∧
        C.quotientRootPointLie B.isMaximalSplitTorus.1.1 a.property.1 hhigh R (Additive.ofMul g) +
          vectorRootPointLie B.i B.isMaximalSplitTorus.1.1 h₂.1
            (hasNoHigherRoots_two_nsmul hhigh) R (Additive.ofMul w) = X := by
  let hS := B.isMaximalSplitTorus.1.1
  let hhigh₂ := hasNoHigherRoots_two_nsmul hhigh
  let V := ratVec he.1 he₂.1 hb
  let W := ratCenter he.1 he₂.1 hb
  have hscal := blockModel_unitScalings B h₂ he he₂ hb M x (t : ℝ) hpts hunit
  have hspan := blockModel_scaledVector B h₂ he he₂ hb M x (t : ℝ) hpts π hπ
  let J := rationalPoints.map D.inclusion
  have hJ (w : rationalPoints U₂) : rationalPoints.map j (J w) = rationalPoints.map j₂ w :=
    map_inclusion w
  have hW (w : rationalPoints U₂) : W (J w) = rationalCoordinateVector e₂ w :=
    ratCenter_inclusion he.1 he₂.1 hb w
  have hV (w : rationalPoints U₂) : V (J w) = 0 := ratVec_inclusion he.1 he₂.1 hb w
  have hm (p : rationalPoints U) := mem_blockModel_iff B (hj := hj) M x (t : ℝ) hpts p
  have hm₂ (w : rationalPoints U₂) :
      J w ∈ M.integralPoints ↔ rationalPoints.map j₂ w ∈ B.filtration x (2 • a.val) t := by
    rw [hm, hJ]
    exact B.mem_filtrationBlock_of_mem_double_iff a h₂ x t t.coe_nonneg _
      (hj₂.pointsEquiv _ w).property
  have hcentral : ∀ p : rationalPoints U, V p = 0 →
      (p ∈ M.integralPoints ↔ ∃ b : Fin m → R, W p =
        (BW : Matrix (Fin m) (Fin m) k) *ᵥ (algebraMap R k ∘ b)) := by
    intro p hp
    obtain ⟨w, hw⟩ := exists_eq_inclusion_of_ratVec_zero he.1 he₂.1 hb p hp
    rw [show p = J w from hw, hm₂, hW]
    exact hBW w
  have hlie := mem_lieLattice_iff_exists_point_coordinates he.1 he₂.1 hb M
    hext hM hscal hspan BW hcentral
  let θV := C.quotientRootPointLie hS a.property.1 hhigh R
  let θW := vectorRootPointLie B.i hS h₂.1 hhigh₂ R
  have hsplit (p : rationalPoints U) (w : rationalPoints U₂) :
      GenericLie.map R j (lieOf he.1 he₂.1 hb R (V p) (W (J w))) =
        θV (Additive.ofMul (hj.pointsEquiv _ p)) + θW (Additive.ofMul (hj₂.pointsEquiv _ w)) := by
    let eLie := representedRootLieEquiv hS B.i h₂.1 hhigh₂ hj₂
    let W₀ := rootPointLieEquiv hS B.i h₂.1 hhigh₂ (Additive.ofMul (hj₂.pointsEquiv _ w))
    let Y : GenericLie R U₂ := (GenericLie.equiv R U₂).symm (eLie.symm W₀)
    have hY : GenericLie.map R j₂ Y = θW (Additive.ofMul (hj₂.pointsEquiv _ w)) := by
      apply (GenericLie.equiv R H).injective
      rw [equiv_vectorRootPointLie, GenericLie.map_apply, LinearEquiv.apply_symm_apply]
      change Lie.targetMapLinear j₂ k (eLie.symm W₀) = W₀.val
      exact congrArg Subtype.val (eLie.apply_symm_apply W₀)
    have hC : GenericLie.map R D.inclusion Y = lieOf he.1 he₂.1 hb R 0 (W (J w)) := by
      apply lie_ext he.1 he₂.1 hb
      · rw [lieVec_map_inclusion, lieVec_lieOf]
      · rw [lieCenter_map_inclusion, lieCenter_lieOf, hW]
        change vectorLieCoordinates e₂ he₂.1 (CommAlgCat.of k k) (eLie.symm W₀) = _
        exact vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv
          hS B.i h₂.1 hhigh₂ hj₂ he₂ w
    have hcomp : D.inclusion ≫ j = j₂ := by
      apply Grp.hom_ext
      exact D.inclusion_comp_hom
    have hSum := lieOf_add he.1 he₂.1 hb R (V p) 0 0 (W (J w))
    rw [add_zero, zero_add] at hSum
    rw [hSum, map_add, map_lieOf_ratVec_zero_eq_quotientRootPointLie he he₂ hb hS
      a.property.1 hhigh, ← hC, ← GenericLie.map_comp, hcomp, hY]
  have hBlock (p : rationalPoints U) (hp : rationalPoints.map j p ∈ B.filtration x a.val t) :
      p ∈ M.integralPoints := by
    rw [hm, KPApartmentData.mem_filtrationBlock]
    exact ⟨_, hp, 1, Subgroup.one_mem _, mul_one _⟩
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨⟨p, hp, hpv⟩, w, hw, hwv, hwc⟩ := (hlie Y).mp hY
    obtain ⟨w', rfl⟩ := exists_eq_inclusion_of_ratVec_zero he.1 he₂.1 hb w hwv
    change V p = lieVec he.1 he₂.1 hb Y at hpv
    change W (J w') = lieCenter he.1 he₂.1 hb Y at hwc
    have hb' := (hm p).mp hp
    rw [KPApartmentData.mem_filtrationBlock, B.apartment.doubleFiltration_of_mem x a.val t h₂]
      at hb'
    obtain ⟨g, hg, z, hz, hgz⟩ := hb'
    let g₀ : rootGroupPoints B.i a.val := ⟨g, B.filtration_le_rootGroup x _ _ hg⟩
    let z₀ : rootGroupPoints B.i (2 • a.val) := ⟨z, B.filtration_le_rootGroup x _ _ hz⟩
    let p' := (hj.pointsEquiv (Over.mk (𝟙 _))).symm g₀
    let z' := (hj₂.pointsEquiv (Over.mk (𝟙 _))).symm z₀
    have ep : rationalPoints.map j p' = g := hj.pointsEquiv_symm_comp g₀
    have ez : rationalPoints.map j₂ z' = z := hj₂.pointsEquiv_symm_comp z₀
    have : Mono j.hom.hom := hj.1
    have hp' : p' * J z' = p := by
      apply (cancel_mono j.hom.hom).mp
      change rationalPoints.map j (p' * J z') = rationalPoints.map j p
      rw [map_mul, hJ, ep, ez, hgz]
    have hvp : V p' = lieVec he.1 he₂.1 hb Y := by
      have hv := ratVec_mul he.1 he₂.1 hb p' (J z')
      change V (p' * J z') = V p' + V (J z') at hv
      rw [hp', hpv, hV, add_zero] at hv
      exact hv.symm
    refine ⟨g₀, hg, hj₂.pointsEquiv _ w', (hm₂ w').mp hw, ?_⟩
    have hg₀ : hj.pointsEquiv (Over.mk (𝟙 _)) p' = g₀ := MulEquiv.apply_symm_apply _ _
    rw [← hg₀, ← hsplit, hvp, hwc, lieOf_lieVec_lieCenter]
  · rintro ⟨g, hg, w, hw, rfl⟩
    let p := (hj.pointsEquiv (Over.mk (𝟙 _))).symm g
    let w' := (hj₂.pointsEquiv (Over.mk (𝟙 _))).symm w
    have ep : rationalPoints.map j p = g := hj.pointsEquiv_symm_comp g
    have ew : rationalPoints.map j₂ w' = w := hj₂.pointsEquiv_symm_comp w
    have hl := (hlie (lieOf he.1 he₂.1 hb R (V p) (W (J w')))).mpr
      ⟨⟨p, hBlock p (ep ▸ hg), (lieVec_lieOf he.1 he₂.1 hb R _ _).symm⟩,
        J w', (hm₂ w').mpr (ew ▸ hw), hV w', (lieCenter_lieOf he.1 he₂.1 hb R _ _).symm⟩
    refine ⟨_, hl, ?_⟩
    rw [hsplit, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "𝒪" => fixedFieldIntegers F

set_option maxHeartbeats 3200000 in
/-- The Lie lattice of a smooth multipliable block model maps to the sum of the intrinsic
vectors of the ordinary depth subgroup in the quotient and of the doubled depth subgroup
in the center. -/
theorem mem_map_lieLattice_iff_multipliableRoot
    {H U U₂ : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    [Smooth H.X.hom] [IsAffineHom U.X.hom] [IsAffineHom U₂.X.hom]
    (B : BuildingData F H) (a : relativeRoots B.i)
    (h₂ : 2 • a.val ∈ relativeRoots B.i)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a.val ∉ relativeRoots B.i)
    {j : U ⟶ H} {j₂ : U₂ ⟶ H} (hj : (subgroup B.i a.val).IsRepresentedBy j)
    (hj₂ : (subgroup B.i (2 • a.val)).IsRepresentedBy j₂)
    (C : DoubleRootCommutatorPairing B.i a.val hj hj₂) [IsAffineHom C.V.X.hom]
    (x : B.Apartment) (t : ℝ≥0) (M : IntegralModel 𝒪 K U) (hM : M.IsSmooth)
    (hpts : (M.integralPoints.map (rationalPoints.map j) : Set (rationalPoints H)) =
      B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.val)
    (X : GenericLie 𝒪 H) :
    X ∈ M.lieLattice.map (GenericLie.map 𝒪 j) ↔
      ∃ (g : rootGroupPoints B.i a.val), (g : rationalPoints H) ∈ B.filtration x a.val t ∧
      ∃ (w : rootGroupPoints B.i (2 • a.val)), (w : rationalPoints H) ∈
        B.filtration x (2 • a.val) t ∧
        C.quotientRootPointLie B.isMaximalSplitTorus.1.1 a.property.1 hhigh 𝒪 (Additive.ofMul g) +
          vectorRootPointLie B.i B.isMaximalSplitTorus.1.1 h₂.1
            (hasNoHigherRoots_two_nsmul hhigh) 𝒪 (Additive.ofMul w) = X := by
  have : IsDiscreteValuationRing 𝒪 :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  have : Infinite (IsLocalRing.ResidueField 𝒪) :=
    SpecialTorusIntegralModel.infinite_residueField_fixedFieldIntegers F
  let hS := B.isMaximalSplitTorus.1.1
  let hhigh₂ := hasNoHigherRoots_two_nsmul hhigh
  obtain ⟨D⟩ := nonempty_heisenbergNormalForm C hS a.property.1 hhigh
  obtain ⟨d, e, he⟩ := C.weightVectorStructure.1
  obtain ⟨m, e₂, he₂⟩ := weightVectorCoordinatesOfNoHigherRoots hS B.i h₂.1 hhigh₂ hj₂
  have hb := D.isBilinearVectorPairing_cocycle hS a.property.1 he he₂
  have hunit (u : 𝒪ˣ) : IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap 𝒪 K).toMonoidHom u) = 0 := by
    have hval := SpecialTorusIntegralModel.valuation_units_eq_one F u
    have h := (IntegerValuation.orderUnits_eq_one_iff (MaximalUnramified.valuation F)
      (Units.map (algebraMap 𝒪 K).toMonoidHom u)).mpr hval
    simp only [IntegerValuation.order, h, toAdd_one, Int.cast_zero]
  obtain ⟨π, hπ⟩ := MaximalUnramified.exists_order_eq_one F
  obtain ⟨BW, hBW⟩ := B.exists_vectorRootCoordinateLattice ⟨2 • a.val, h₂⟩ hhigh₂ hj₂ he₂ x t
  exact mem_map_lieLattice_iff_multipliableRoot_of_chart B a h₂ hhigh hj hj₂ C x t M hM hpts
    he he₂ hb
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    hunit π hπ BW hBW X

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
