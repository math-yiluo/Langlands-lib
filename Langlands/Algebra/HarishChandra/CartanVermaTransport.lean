import Langlands.Algebra.HarishChandra.CartanVermaCenter
import Langlands.Algebra.HarishChandra.ShiftedCartanProjection
import Langlands.Algebra.HarishChandra.SplitCartanEquivalence
import Langlands.Algebra.LieEnvelopingEquiv

/-! # Transport of shifted Verma central scalars between Cartans -/

set_option autoImplicit false

noncomputable section

open LieModule Langlands.Algebra.LieEnvelopingEquiv
open scoped BigOperators

namespace Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {H : LieSubalgebra ℂ L} {K : LieSubalgebra ℂ M}
  (e : L ≃ₗ⁅ℂ⁆ M) (hmap : H.map e.toLieHom = K)

local notation "eH" => e.ofSubalgebras H K hmap
local notation "eHinv" => LieEquiv.toLinearEquiv (LieEquiv.symm eH)

/-- Transport a weight basis through a Lie equivalence carrying one Cartan to another. -/
def WeightBasis.mapLieEquiv (B : WeightBasis H) : WeightBasis K where
  n := B.n
  b := B.b.map e.toLinearEquiv
  w i := (B.w i).comp (eHinv).toLinearMap
  mem i := by
    let χ (y : K) := B.w i ((eH).symm y)
    have he : χ ∘ eH = ⇑(B.w i) := by
      funext x
      change B.w i ((eH).symm (eH x)) = B.w i x
      rw [LieEquiv.symm_apply_apply]
    exact (e.mem_weightSpace_apply_iff hmap χ (B.b i)).mpr (he.symm ▸ B.mem i)
  line i j hi hij := by
    apply B.line i j
    · intro h
      apply hi
      funext x
      change B.w i ((eH).symm x) = 0
      exact congrFun h _
    · ext x
      have hx := LinearMap.congr_fun hij (eH x)
      change B.w i ((eH).symm (eH x)) = B.w j ((eH).symm (eH x)) at hx
      simpa only [LieEquiv.symm_apply_apply] using hx

theorem WeightBasis.rho_mapLieEquiv (B : WeightBasis H) (X : H) :
    (B.mapLieEquiv e hmap).rho (eH X) = (B.rho X).comp (eHinv).toLinearMap := by
  classical
  have hpos : Finset.univ.filter (fun i => 0 < ((B.mapLieEquiv e hmap).w i (eH X)).re) =
      Finset.univ.filter (fun i : Fin B.n => 0 < (B.w i X).re) :=
    Finset.filter_congr fun i _ => by
      change 0 < (B.w i ((eH).symm (eH X))).re ↔ 0 < (B.w i X).re
      rw [LieEquiv.symm_apply_apply]
  unfold WeightBasis.rho
  rw [hpos]
  ext x
  simp only [LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, WeightBasis.mapLieEquiv, LinearEquiv.coe_coe]

theorem WeightBasis.isRealRegular_mapLieEquiv (B : WeightBasis H) {X : H}
    (hX : IsRealRegular H X) : IsRealRegular K (eH X) := by
  rw [(B.mapLieEquiv e hmap).isRealRegular_iff]
  intro i hi
  have hne : ⇑(B.w i) ≠ 0 := by
    intro h
    apply hi
    funext y
    exact congrFun h ((eH).symm y)
  change (B.w i ((eH).symm (eH X))).re ≠ 0
  rw [LieEquiv.symm_apply_apply]
  exact (B.isRealRegular_iff X).mp hX i hne

private theorem mem_positiveRootSubmodule_symm {X : H} {y : M}
    (hy : y ∈ positiveRootSubmodule K (eH X)) :
    e.symm y ∈ positiveRootSubmodule H X := by
  apply (show positiveRootSubmodule K (eH X) ≤
      (positiveRootSubmodule H X).comap e.symm.toLinearEquiv.toLinearMap from ?_) hy
  refine iSup₂_le fun χ hχ y hy => ?_
  have hw : e.symm y ∈ weightSpace L (χ ∘ eH) :=
    (e.mem_weightSpace_apply_iff hmap χ (e.symm y)).mp (by simpa using hy)
  exact (le_iSup₂_of_le
    (f := fun (χ' : H → ℂ) (_ : 0 < (χ' X).re) => (weightSpace L χ' : Submodule ℂ L))
    (χ ∘ eH) hχ le_rfl) hw

variable [FiniteDimensional ℂ L] [FiniteDimensional ℂ M]

/-- The central scalar at a highest weight is preserved by simultaneous
transport of the Cartan, the chamber, the weight, and the central element. -/
theorem highestWeightVermaCentralCharacter_mapLieEquiv
    (hC : IsSplitCartan H) (hK : IsSplitCartan K)
    {X : H} (hX : IsRealRegular H X) (hY : IsRealRegular K (eH X))
    (ν : H →ₗ[ℂ] ℂ) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    highestWeightVermaCentralCharacter hK hY (ν.comp (eHinv).toLinearMap)
        (center (enveloping e) z) =
      highestWeightVermaCentralCharacter hC hX ν z := by
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hX
  obtain ⟨V, _, _, π, w, _, hw, hpos, hweight, _⟩ :=
    B.exists_highestWeightModule hC.isLieAbelian ν
  let π' := π.comp e.symm.toLieHom
  have hpositive (y : M) (hy : y ∈ positiveRootSubmodule K (eH X)) :
      π' y w = 0 := hpos _ (mem_positiveRootSubmodule_symm e hmap hy)
  have hweight' (y : K) : π' (y : M) w = (ν.comp (eHinv).toLinearMap) y • w := by
    obtain ⟨x, rfl⟩ := (eH).surjective y
    change π (e.symm (e (x : L))) w = ν ((eH).symm (eH x)) • w
    rw [e.symm_apply_apply, LieEquiv.symm_apply_apply]
    exact hweight x
  have hT : (UniversalEnvelopingAlgebra.lift ℂ π').comp (enveloping e).toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ π := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ π' (enveloping e (UniversalEnvelopingAlgebra.ι ℂ x)) =
      UniversalEnvelopingAlgebra.lift ℂ π (UniversalEnvelopingAlgebra.ι ℂ x)
    rw [enveloping_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    change π (e.symm (e x)) = π x
    rw [e.symm_apply_apply]
  have hs₁ := highestWeightVector_center hC hX ν π w hpos hweight z
  have hs₂ := highestWeightVector_center hK hY (ν.comp (eHinv).toLinearMap) π' w
    hpositive hweight' (center (enveloping e) z)
  have heq := congrArg (fun A : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V =>
    A z.val w) hT
  exact smul_left_injective ℂ hw (hs₂.symm.trans (heq.trans hs₁))

/-- The transported Harish-Chandra parameter gives the transported central
scalar even when the target chamber and weight basis are chosen independently. -/
theorem WeightBasis.shiftedVermaCentralCharacter_mapLieEquiv
    (B : WeightBasis H) (C : WeightBasis K)
    (hC : IsSplitCartan H) (hK : IsSplitCartan K)
    {X : H} (hX : IsRealRegular H X) {Y : K} (hY : IsRealRegular K Y)
    (ν : H →ₗ[ℂ] ℂ) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    highestWeightVermaCentralCharacter hK hY ((ν.comp (eHinv).toLinearMap) - C.rho Y)
        (center (enveloping e) z) =
      highestWeightVermaCentralCharacter hC hX (ν - B.rho X) z := by
  let hY' := B.isRealRegular_mapLieEquiv e hmap hX
  rw [C.highestWeightVermaCentralCharacter_shift_eq hK hY hY',
    C.rho_eq (B.mapLieEquiv e hmap), B.rho_mapLieEquiv, ← LinearMap.sub_comp]
  exact highestWeightVermaCentralCharacter_mapLieEquiv e hmap hC hK hX hY' (ν - B.rho X) z

end Langlands.Algebra.HarishChandra
