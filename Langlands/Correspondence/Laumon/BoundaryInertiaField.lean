import Langlands.Correspondence.Laumon.BoundaryNeighbourhood
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseGaloisDescent

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Scheme ProEtale

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]

local notation "Ω₀" => SeparableClosure C.functionField
set_option quotPrecheck false in
local notation "Aₛ" Q => inertiaIntegersObj (R := Γ(C, W)) (K := C.functionField) (Ω := Ω₀) Q

variable (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]

/-- The inertia fixed field of the separable closure at a place of the curve. -/
abbrev placeInertiaField : IntermediateField C.functionField Ω₀ :=
  IntermediateField.fixedField (Q.inertia Gal(Ω₀/C.functionField))

/-- The generic point of the inertia-invariant neighbourhood. -/
abbrev boundaryInertiaInclusion : Spec (.of (placeInertiaField Q)) ⟶ Spec (Aₛ Q) :=
  Spec.map (R := Aₛ Q) (S := .of (placeInertiaField Q))
    (ConcreteCategory.ofHom (C := CommRingCat) (algebraMap (Aₛ Q) (placeInertiaField Q)))

variable (U : C.Opens) [Nonempty U]

/-- The inertia fixed field as a point of the open curve. -/
abbrev boundaryInertiaPoint : Spec (.of (placeInertiaField Q)) ⟶ U :=
  specFieldMap C.functionField (placeInertiaField Q) ≫ curveGenericPoint C U

instance weaklyEtale_boundaryInertiaPoint : WeaklyEtale (boundaryInertiaPoint Q U) := by
  unfold boundaryInertiaPoint
  infer_instance

/-- The generic lift through the separable closure factors through the inertia fixed field. -/
theorem boundaryGenericLift_factor :
    specFieldMap (placeInertiaField Q) Ω₀ ≫ boundaryInertiaInclusion Q = boundaryGenericLift Q := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
    (Ideal.coe_algebraMap_fixedField C.functionField Q)))

variable (hW : IsAffineOpen W)

/-- The generic point of the neighbourhood is over the specified point of the open curve. -/
theorem boundaryInertiaInclusion_comp :
    boundaryInertiaInclusion Q ≫ specInertiaInvariantsTo hW Q = boundaryInertiaPoint Q U ≫ U.ι := by
  rw [boundaryInertiaPoint, Category.assoc, curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem_ι]
  change _ = _ ≫ C.fromSpecFunctionField
  rw [hW.fromSpecFunctionField_eq, ← Category.assoc, ← Spec.map_comp]
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext
    (((Ideal.inertiaInvariantsToField C.functionField Q).commutes r).trans
      (IsScalarTower.algebraMap_apply Γ(C, W) C.functionField Ω₀ r)))

private abbrev boundaryChartPoint (q : Spec (Aₛ Q)) : PrimeSpectrum Γ(C, W) :=
  PrimeSpectrum.comap (algebraMap Γ(C, W) (Aₛ Q)) q

private theorem specInertiaInvariantsTo_apply_of_bot (q : Spec (Aₛ Q))
    (he : boundaryChartPoint Q q = ⊥) :
    specInertiaInvariantsTo hW Q q = genericPoint C := by
  change hW.fromSpec (boundaryChartPoint Q q) = genericPoint C
  rw [he, ← genericPoint_eq_bot_of_affine]
  exact genericPoint_eq_of_isOpenImmersion hW.fromSpec

variable (z : C) (hzW : z ∈ W)

private theorem specInertiaInvariantsTo_apply_of_closed (q : Spec (Aₛ Q))
    (he : boundaryChartPoint Q q = hW.primeIdealOf ⟨z, hzW⟩) :
    specInertiaInvariantsTo hW Q q = z := by
  change hW.fromSpec (boundaryChartPoint Q q) = z
  rw [he, hW.fromSpec_primeIdealOf]

variable [IsDedekindDomain Γ(C, W)]
  [hp : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal.IsMaximal]
  [Q.LiesOver (hW.primeIdealOf ⟨z, hzW⟩).asIdeal]

set_option quotPrecheck false in
local notation "p" => (hW.primeIdealOf ⟨z, hzW⟩).asIdeal

private theorem boundaryChartPoint_eq (q : Spec (Aₛ Q)) :
    boundaryChartPoint Q q = ⊥ ∨ boundaryChartPoint Q q = hW.primeIdealOf ⟨z, hzW⟩ := by
  let q₀ := boundaryChartPoint Q q
  have hle : q₀.asIdeal ≤ p := by
    intro a ha
    by_contra ham
    have hu := Ideal.isUnit_algebraMap_inertiaInvariants C.functionField p Q ham
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
  by_cases he : q₀.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext he)
  · exact Or.inr (PrimeSpectrum.ext ((q₀.isPrime.isMaximal he).eq_of_le hp.ne_top hle))

include hzW in
/-- The image of the inertia-invariant neighbourhood on the curve consists of points over the
generic point and the closed point below the place. -/
theorem specInertiaInvariantsTo_apply_eq (q : Spec (Aₛ Q)) :
    specInertiaInvariantsTo hW Q q = genericPoint C ∨ specInertiaInvariantsTo hW Q q = z :=
  (boundaryChartPoint_eq Q hW z hzW q).imp
    (specInertiaInvariantsTo_apply_of_bot Q hW q)
    (specInertiaInvariantsTo_apply_of_closed Q hW z hzW q)

/-- If the closed point is outside the open curve, the base change of the neighbourhood
to the open curve is the spectrum of the inertia fixed field. -/
theorem boundaryInertiaIsPullback (hzU : z ∉ U) (hp0 : p ≠ ⊥) :
    IsPullback (boundaryInertiaInclusion Q) (boundaryInertiaPoint Q U)
      (specInertiaInvariantsTo hW Q) U.ι := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have : IsFractionRing Γ(C, W) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C W hW
  let := (Aₛ Q).commRing
  have : IsLocalization.Away (algebraMap Γ(C, W) (Aₛ Q) a) (placeInertiaField Q) :=
    Ideal.isLocalization_away_inertiaInvariants C.functionField p Q ha ha0
  have : IsOpenImmersion (boundaryInertiaInclusion Q) :=
    IsOpenImmersion.of_isLocalization (algebraMap Γ(C, W) (Aₛ Q) a)
  refine (IsOpenImmersion.isPullback (boundaryInertiaPoint Q U) (boundaryInertiaInclusion Q)
    U.ι (specInertiaInvariantsTo hW Q) (boundaryInertiaInclusion_comp Q U hW) ?_).flip
  rw [Scheme.Opens.opensRange_ι]
  ext q
  change specInertiaInvariantsTo hW Q q ∈ U ↔ q ∈ (boundaryInertiaInclusion Q).opensRange
  rw [Scheme.Hom.mem_opensRange]
  change _ ↔ q ∈ Set.range (PrimeSpectrum.comap (algebraMap (Aₛ Q) (placeInertiaField Q)))
  rw [PrimeSpectrum.localization_away_comap_range (placeInertiaField Q) (algebraMap Γ(C, W) (Aₛ Q) a)]
  change _ ↔ a ∉ (boundaryChartPoint Q q).asIdeal
  rcases boundaryChartPoint_eq Q hW z hzW q with he | he
  · rw [specInertiaInvariantsTo_apply_of_bot Q hW q he, he, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    exact iff_of_true (genericPoint_mem_open C U) ha0
  · rw [specInertiaInvariantsTo_apply_of_closed Q hW z hzW q he, he]
    exact iff_of_false hzU (not_not_intro ha)

include hzW in
private theorem boundaryInterior_range (hzU : z ∈ U) :
    Set.range (specInertiaInvariantsTo hW Q) ⊆ Set.range U.ι := by
  rintro y ⟨q, rfl⟩
  have hmem : specInertiaInvariantsTo hW Q q ∈ U := by
    rcases specInertiaInvariantsTo_apply_eq Q hW z hzW q with h | h
    · rw [h]
      exact genericPoint_mem_open C U
    · rwa [h]
  exact ⟨⟨_, hmem⟩, rfl⟩

/-- When the closed point belongs to the open curve, the whole neighbourhood maps to it. -/
def boundaryInteriorLift (hzU : z ∈ U) : Spec (Aₛ Q) ⟶ U :=
  IsOpenImmersion.lift U.ι (specInertiaInvariantsTo hW Q) (boundaryInterior_range Q U hW z hzW hzU)

theorem boundaryInteriorLift_comp (hzU : z ∈ U) :
    boundaryInteriorLift Q U hW z hzW hzU ≫ U.ι = specInertiaInvariantsTo hW Q :=
  IsOpenImmersion.lift_fac _ _ _

/-- If the closed point is in the open curve, its base change retains the entire neighbourhood. -/
theorem boundaryInteriorIsPullback (hzU : z ∈ U) :
    IsPullback (𝟙 (Spec (Aₛ Q))) (boundaryInteriorLift Q U hW z hzW hzU)
      (specInertiaInvariantsTo hW Q) U.ι :=
  (IsOpenImmersion.isPullback_lift_id _ _ (boundaryInterior_range Q U hW z hzW hzU)).flip

end Langlands.Henniart.Laumon
