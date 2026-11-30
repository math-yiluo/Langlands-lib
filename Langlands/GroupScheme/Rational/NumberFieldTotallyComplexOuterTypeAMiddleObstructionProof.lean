import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexOuterTypeAMiddleObstruction
import Langlands.GroupScheme.SimplyConnected.MiddleUnitaryChart
import Langlands.Algebra.NumberFieldUnitaryDiscriminantDegree
import Langlands.Algebra.CentralSimple.HyperbolicLandherr
import Langlands.Algebra.CentralSimple.SeparablyClosedSplitting
import Langlands.GroupScheme.Examples.UnitaryAlgebraHyperbolicTorus
import Langlands.LinearAlgebra.UnitaryTwistedChartNonsplitNorm

/-! # Anisotropic outer forms of type `A_{2m+1}` over totally complex fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle

open Langlands.CentralSimple Langlands.GroupScheme.SU3Root

variable {K L : Type u} [Field K] [NumberField K] [IsTotallyComplex K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {F : IntermediateField K L}
  [Algebra.IsQuadraticExtension K F] {m : ℕ} (c : Cocycle F (Fin (2 * (m + 1))))

/-- **Hyperbolic idempotents of a chart with trivial discriminant.** Over a totally complex
number field, if the discriminant class of the unitary chart `c` vanishes, its algebra `B`
has an idempotent `e` with `τ e = 1 - e` and a unit `P` with `P e = (1 - e) P`. -/
theorem exists_hyperbolic_idempotent_of_chartDiscriminantClass_eq_zero
    (hzero : c.chartDiscriminantClass = 0) :
    ∃ (e : c.Alg) (P : c.Algˣ), e * e = e ∧ c.involution e = 1 - e ∧
      (P : c.Alg) * e = (1 - e) * P := by
  classical
  have : IsArtinianRing c.Alg := IsArtinianRing.of_finite F c.Alg
  obtain ⟨r, _, D, _, _, _, ⟨Φ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F c.Alg
  have : Algebra.IsCentral F D := isCentral_of_algEquiv_matrix Φ
  have hr : Even r := c.even_matrixSize_of_chartDiscriminantClass_eq_zero Φ hzero
  have hσ : ∃ ω : F, (conjugation K F : F →+* F) ω ≠ ω := by
    by_contra h
    push Not at h
    exact conjugation_ne_one K F (AlgEquiv.ext h)
  obtain ⟨y, e₀, j, hy, he₀, hye₀, hj⟩ := exists_hyperbolic_twist hr Φ
    (conjugation K F : F →+* F) hσ c.involution
    (fun x y => c.involution.map_add x y) (fun x y => c.involution.map_mul x y)
    (fun x => c.involution.apply_apply x) (fun l => c.involution_algebraMap l)
  refine exists_hyperbolic_idempotent K F c.Alg c.involution c.involution_algebraMap y hy e₀ he₀
    hye₀ j hj ?_
  intro v _ n f H _ hH hf
  have : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  exact c.exists_star_mul_eq_det_of_chartDiscriminantClass_eq_zero hzero (v.adicCompletion K) n
    f H hH hf

/-- **Charts with trivial discriminant are isotropic.** Over a totally complex number field,
if the discriminant class of the unitary chart `c` vanishes, then `SU(B, τ)` is not
anisotropic. -/
theorem not_isAnisotropic_of_chartDiscriminantClass_eq_zero
    (hzero : c.chartDiscriminantClass = 0) :
    ¬ GroupScheme.IsAnisotropic (GroupScheme.UnitaryAlgebra.groupScheme F c.involution) := by
  obtain ⟨e, P, he, hτe, hP⟩ := c.exists_hyperbolic_idempotent_of_chartDiscriminantClass_eq_zero
    hzero
  exact GroupScheme.UnitaryAlgebra.not_isAnisotropic_of_idempotent F c.involution he hτe P hP

end Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle

namespace Langlands.GroupScheme.OuterTypeAUnitaryAlgebra.MiddleUnitaryChart

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] {m : ℕ}
  {β : BrauerGroup.{u, u} K}

/-- **Charts with trivial class give isotropic groups.** Over a totally complex number field,
if a middle unitary chart of `H` records the trivial Brauer class, then `H` is not
anisotropic. -/
theorem not_isAnisotropic_of_eq_zero (C : MiddleUnitaryChart H m β) (hβ : β = 0) :
    ¬ IsAnisotropic H := by
  intro hanis
  have hcls : C.cocycle.chartDiscriminantClass = 0 := C.class_eq ▸ hβ
  obtain ⟨eB, P, he, hτe, hP⟩ :=
    C.cocycle.exists_hyperbolic_idempotent_of_chartDiscriminantClass_eq_zero hcls
  obtain ⟨f, hf⟩ :=
    UnitaryAlgebra.exists_ne_zero_hom_gm C.F C.cocycle.involution he hτe P hP
  apply hf
  have h0 : f ≫ C.groupIso.hom = 0 :=
    hanis.hom_eq_zero_of_isSplitTorus isSplitTorus_gm (f ≫ C.groupIso.hom)
  have hfi : f = (f ≫ C.groupIso.hom) ≫ C.groupIso.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfi, h0, Limits.zero_comp]

end Langlands.GroupScheme.OuterTypeAUnitaryAlgebra.MiddleUnitaryChart

namespace Langlands.GroupScheme

/-- **The middle Tits obstruction of anisotropic outer type `A_{2m+1}`.** Over a totally
complex number field, an anisotropic simply connected absolutely almost-simple group of outer
type `A_{2m+1}` has nonzero Tits obstruction at the middle fundamental weight. -/
theorem numberFieldTotallyComplexOuterTypeAMiddleObstruction :
    NumberFieldTotallyComplexOuterTypeAMiddleObstructionStatement.{u} := by
  intro K _ _ hK H _ _ d m e hsc _ hA hσ hanis w hw hzero
  have houter : ¬ d.StarIsTrivial := by
    obtain ⟨σ, a, ha⟩ := hσ
    exact fun h => ha (h σ a)
  obtain ⟨C⟩ := OuterTypeAUnitaryAlgebra.exists_middleUnitaryChart e hsc hA houter w hw
  exact C.not_isAnisotropic_of_eq_zero hzero hanis

end Langlands.GroupScheme
