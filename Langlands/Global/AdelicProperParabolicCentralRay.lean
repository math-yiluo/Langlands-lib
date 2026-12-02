import Langlands.Global.AdelicCentralLogParameter
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.AdelicHalfModulusRootProductProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationIntrinsicRoots
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof

/-! # A positive Levi central ray for the proper-parabolic modulus -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Set
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus
  RealTorusSpace TensorProduct

section SmoothPositiveRay

variable {F : Type} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d M.X.hom)

set_option maxHeartbeats 1550000 in
/-- Exponentiate a real split-torus log functional as a smooth one-parameter subgroup
in the actual infinite adelic points of its Levi. -/
theorem exists_smooth_splitComponentRay (ha : IsSplitComponent a) (ℓ : RealCharacterDual F A.toGrp) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hsmooth
    ∃ (c : ℝ → InfiniteAdelicGroupPoints F M) (b : ℝ → intrinsicSubgroup F A),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧ (∀ t m, Commute (c t) m) ∧
      (∀ t, ofInfinite F M (c t) = positivePointMap F M A a (b t)) ∧
      (∀ t, characterLog F A.toGrp (b t).val = t • ℓ) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hsmooth
  have hA := ha.1.1.1
  obtain ⟨I, _, ⟨e₀⟩⟩ := hA
  let : Fintype I := Fintype.ofFinite I
  let r := Fintype.card I
  let σ : ULift (Fin r) ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
  let e : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ σ)
  let S := positiveLogEquiv F A (ULift (Fin r)) e
  let b (t : ℝ) := S.symm (Multiplicative.ofAdd (t • ℓ))
  let B (t : ℝ) := positivePointMap F M A a (b t)
  let c (t : ℝ) := infinite F M (B t)
  let u : ULift (Fin r) → ℝ := fun i => ℓ (coordinateCharacter F (ULift (Fin r)) A e i) / (Module.finrank ℚ F : ℝ)
  let J : ℝ →L[ℝ] (ULift (Fin r) → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hLogPoint (t : ℝ) : logarithmicPoint F M A a e (J t) = B t := by
    apply congrArg (positivePointMap F M A a)
    apply Subtype.ext
    change full F _ A e (fun i => expUnit (J t i)) = full F _ A e (logParameters F A _ e (t • ℓ))
    congr 1
    funext i
    change expUnit (t * u i) = expUnit ((t * ℓ (coordinateCharacter F (ULift (Fin r)) A e i)) /
      (Module.finrank ℚ F : ℝ))
    rw [show u i = _ from rfl, mul_div_assoc]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c :=
    ((contMDiff_infinite_logarithmicPoint F M A a e hsmooth).comp J.contDiff.contMDiff).congr
      fun t => congrArg (infinite F M) (hLogPoint t).symm
  have hBInf (t : ℝ) : ofInfinite F M (c t) = B t := by
    have hfin := RepresentationGrowth.finite_positivePointMap F A a ha.1.1.1 (b t)
    change finite F M (B t) = 1 at hfin
    rw [ofInfinite_eq_pair, show c t = infinite F M (B t) from rfl, ← hfin, pair_projections]
  refine ⟨c, b, hsm, ?_, ?_, ?_, hBInf, fun t => ?_⟩
  · have hb0 : b 0 = 1 := by
      change S.symm (Multiplicative.ofAdd (0 • ℓ)) = 1
      rw [zero_smul]
      exact map_one S.symm
    simp only [c, B, hb0, map_one]
  · intro s t
    have hb : b (s + t) = b s * b t := by
      change S.symm (Multiplicative.ofAdd ((s + t) • ℓ)) = _
      rw [add_smul]
      exact map_mul S.symm (Multiplicative.ofAdd (s • ℓ)) (Multiplicative.ofAdd (t • ℓ))
    simp only [c, B, hb, map_mul]
  · intro t m
    have h := (positivePointMap_commute F M A a ha.1.2 (b t) (ofInfinite F M m)).map (infinite F M).toMonoidHom
    change Commute (c t) (infinite F M (ofInfinite F M m)) at h
    rwa [infinite_ofInfinite] at h
  · exact congrArg Multiplicative.toAdd (S.apply_symm_apply (Multiplicative.ofAdd (t • ℓ)))

end SmoothPositiveRay

section ProperParabolic

variable {F : Type} [Field F] {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)

local notation "ν" => ParabolicRootPresentation.splitComponentCocharacter r
local notation "χ" => Lie.adjointDeterminantCharacter P

set_option maxHeartbeats 1300000 in
/-- On the specified Levi split component, the parabolic modulus character is the positive
weight sum for the defining cocharacter. -/
theorem parabolicModulus_restrict_splitComponent :
    characterRestrict (a ≫ l) χ = positiveWeightCharacter (a ≫ l ≫ p) ν := by
  let ζ := CommGroupScheme.groupHom ν ≫ a ≫ l ≫ p
  let := r.isCompatible.parabolic.isClosedSubgroup.mono
  let := (r.isCompatible.levi.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup).mono
  have hP : (Dynamic.parabolic ζ).IsRepresentedBy p :=
    ⟨Over.mono_of_mono_left _, r.parabolic_eq_splitComponentCocharacter⟩
  have hM : (Dynamic.centralizer ζ).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.levi_eq_splitComponentCocharacter⟩
  let U := Dynamic.Affine.unipotentScheme ζ
  let hU := Dynamic.Affine.isRepresentedBy_unipotentHom ζ
  let : IsAffineHom U.X.hom := (Dynamic.Affine.isClosedSubgroup_unipotentHom ζ).isAffineHom
  let : LocallyOfFiniteType U.X.hom := (Dynamic.Affine.isClosedSubgroup_unipotentHom ζ).locallyOfFiniteType
  let c := Lie.finiteCoordinates U
  have hl : Dynamic.centralizerToParabolic hP hM = l :=
    hP.hom_ext (Dynamic.centralizerToParabolic_comp hP hM)
  have hd := Dynamic.characterRestrict_adjointDeterminantCharacter_parabolic hP hM hU c
  rw [hl] at hd
  let ha := r.isCompatible.splitComponent
  have hA := ha.1.1.1
  let : IsAffineHom A.toGrp.X.hom := hA.isAffineHom
  let : IsAffine A.toGrp.X.left := isAffine_of_isAffineHom A.toGrp.X.hom
  rw [characterRestrict_comp, AddMonoidHom.comp_apply, hd, map_add,
    Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral M a ha.1.2, add_zero]
  exact characterRestrict_centralizerAdjointDeterminant hA (a ≫ l ≫ p) ν hM hU a rfl c

set_option maxHeartbeats 1850000 in
/-- For a proper parabolic the positive weight sum has strictly positive evaluation
at the defining split-component cocharacter. -/
theorem parabolicModulus_positive_on_definingCocharacter (hG : IsConnectedReductive G)
    (hProper : SubgroupFunctor.range p ≠ ⊤) :
    0 < latticePairing A (rationalCharacters.equivCharacterLattice A (characterRestrict (a ≫ l) χ)) ν := by
  classical
  obtain ⟨α, hα, hαJ⟩ : ∃ α ∈ simpleRelativeRoots r.data.i r.data.ν, α ∉ r.data.J := by
    by_contra! H
    have hJ := le_antisymm r.isCompatible.subset_simpleRoots H
    apply hProper
    rw [r.isCompatible.parabolic_eq, hJ,
      (standardParabolicEndpoints F G hG r.data.T r.data.i r.isCompatible.maximalSplit r.data.ν
        r.isCompatible.generic).2.2.1]
  let β := r.data.f ≫ α
  have hβ := r.restrict_mem_intrinsicPositiveRoots hα hαJ
  have hA := r.isCompatible.splitComponent.1.1.1
  let mult (root : characterLattice A) := if 0 < latticePairing A root ν then
    Module.finrank F (weightSpace (a ≫ l ≫ p) root) else 0
  have hmFin : (Function.support mult).Finite :=
    (hA.finite_weightSupport (a ≫ l ≫ p)).subset fun root hroot hbot => by
      apply hroot
      simp [mult, hbot]
  let I := hmFin.toFinset
  have hmβ : 0 < mult β := by
    let : FiniteDimensional F (Additive (G.lieKernel F)) := Lie.finiteDimensional_lieKernel G
    rw [show mult β = _ from ite_eq_left hβ.2]
    exact Nat.pos_of_ne_zero fun hn => hβ.1.2 (Submodule.finrank_eq_zero.mp hn)
  have hβI : β ∈ I := hmFin.mem_toFinset.mpr hmβ.ne'
  have hsum : characterRestrict (a ≫ l) χ =
      ∑ root ∈ I, mult root • (rationalCharacters.equivCharacterLattice A).symm root := by
    rw [parabolicModulus_restrict_splitComponent r]
    change (∑ᶠ root, mult root • (rationalCharacters.equivCharacterLattice A).symm root) = _
    apply finsum_eq_sum_of_support_subset
    intro root hroot
    exact hmFin.mem_toFinset.mpr fun hmroot => hroot (by simp only [hmroot, zero_smul])
  let χν : rationalCharacters A.toGrp →+ ℤ :=
    ((latticePairing A).flip ν).toAddMonoidHom.comp (rationalCharacters.equivCharacterLattice A).toAddMonoidHom
  change 0 < χν (characterRestrict (a ≫ l) χ)
  rw [hsum, map_sum]
  have he (root : characterLattice A) : χν (mult root • (rationalCharacters.equivCharacterLattice A).symm root) =
      (mult root : ℤ) * latticePairing A root ν := by
    rw [map_nsmul, nsmul_eq_mul]
    change (mult root : ℤ) * latticePairing A
      ((rationalCharacters.equivCharacterLattice A) ((rationalCharacters.equivCharacterLattice A).symm root)) ν = _
    rw [AddEquiv.apply_symm_apply]
  simp only [he]
  apply Finset.sum_pos' (fun root hroot => ?_) ⟨β, hβI, mul_pos (Int.natCast_pos.mpr hmβ) hβ.2⟩
  have hmroot : mult root ≠ 0 := hmFin.mem_toFinset.mp hroot
  have hrootpos : 0 < latticePairing A root ν := by
    by_contra hneg
    exact hmroot (ite_eq_right hneg)
  exact mul_nonneg (Int.natCast_nonneg _) hrootpos.le

variable [NumberField F]

/-- The defining cocharacter of a proper parabolic gives a smooth split-central Levi
one-parameter group. Its logarithmic direction evaluates positively on the modulus. -/
def ProperParabolicPositiveModulusRayStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›;
  have := ‹IsAffine G.X.left›;
  have := ‹LocallyOfFiniteType G.X.hom›;
  IsConnectedReductive G → SubgroupFunctor.range p ≠ ⊤ →
  ∀ {d : ℕ} (hsM : SmoothOfRelativeDimension d M.X.hom),
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hsM
    ∃ (c : ℝ → InfiniteAdelicGroupPoints F M) (C : RealCharacterDual F P),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧ (∀ t m, Commute (c t) m) ∧
      (∀ t, ofInfinite F M (c t) ∈ RestrictionSplitCentre.canonicalSubgroup F M) ∧
      (∀ t, characterLog F P (map F M P l (ofInfinite F M (c t))) = t • C) ∧ 0 < C χ

include r in
set_option maxHeartbeats 1400000 in
theorem properParabolicPositiveModulusRay : ProperParabolicPositiveModulusRayStatement (p := p) (l := l) := by
  intro hG hProper d hsM
  let ℓ : RealCharacterDual F A.toGrp := cocharacterFunctional ((1 : ℝ) ⊗ₜ[ℤ] ν)
  let C : RealCharacterDual F P := realCharacterDualMap F A.toGrp P (a ≫ l) ℓ
  let ha := r.isCompatible.splitComponent
  obtain ⟨c, b, hsm, h0, hadd, hComm, hMap, hLog⟩ := exists_smooth_splitComponentRay a hsM ha ℓ
  refine ⟨c, C, hsm, h0, hadd, hComm, fun t => ?_, fun t => ?_, ?_⟩
  · rw [hMap t, ← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup ha]
    exact ⟨(b t).val, (b t).property, rfl⟩
  · rw [hMap t]
    change characterLog F P (map F M P l (map F A.toGrp M a (b t).val)) = _
    rw [← map_comp_apply_of_hom, characterLog_map, hLog t, map_smul]
  · change 0 < pair A ((1 : ℝ) ⊗ₜ[ℤ]
      rationalCharacters.equivCharacterLattice A (characterRestrict (a ≫ l) χ)) ((1 : ℝ) ⊗ₜ[ℤ] ν)
    rw [pair_tmul_tmul, one_mul, one_mul]
    exact_mod_cast parabolicModulus_positive_on_definingCocharacter r hG hProper

end ProperParabolic

end Langlands.Global
