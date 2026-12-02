import Langlands.GroupScheme.Descent.FiniteUnramifiedIntegers
import Langlands.GroupScheme.Descent.FiniteCoefficientIsomorphism
import Langlands.GroupScheme.Descent.Data
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Galois.Local.SeparableHenselian

/-! # Relative tori over `𝒪[F]` split over the integers of a finite unramified extension -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.GroupScheme.IntegralModel.UnramifiedTorusSplitting

open Langlands.LocalGalois Langlands.LocalGalois.Separable

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance unramifiedTorusSplittingNormedField : NontriviallyNormedField F :=
  localNormedField F
local instance unramifiedTorusSplittingUltrametric : IsUltrametricDist F :=
  localNormedField_ultrametric F
local instance unramifiedTorusSplittingComplete : CompleteSpace F :=
  localNormedField_complete F

/-- The spectral valuation of an algebraic extension extends the canonical valuation of `F`. -/
theorem spectralValuation_hasExtension (L : Type u) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F L) where
  val_isEquiv_comap x y := by
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      spectralNorm F L (algebraMap F L x) ≤ spectralNorm F L (algebraMap F L y)
    simp only [spectralNorm_extends]
    exact (localNormedField_le F x y).symm

local instance unramifiedTorusSplittingHasExtension (L : Type u) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F L) :=
  spectralValuation_hasExtension F L

local instance unramifiedTorusSplittingIntegerAlgebra (L : Type u) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] : Algebra ↥𝒪[F] (extensionIntegers F L) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F L)

local instance unramifiedTorusSplittingFixedAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- For an intermediate field inside the inertia fixed field, the coefficient subring of the
maximal unramified integers maps onto the spectral integers by an `𝒪[F]`-algebra map. -/
def integerCoefficientsAlgHom (E : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F E] (hE : E ≤ inertiaFixedField F) :
    Descent.FiniteUnramified.integerCoefficients F E →ₐ[↥𝒪[F]] extensionIntegers F E :=
  { (Descent.FiniteUnramified.integerCoefficientsEquiv F E hE).toRingHom with
    commutes' := fun _ => rfl }

/-- A relative torus over `𝒪[F]` splits over the spectral integers of a finite Galois
arithmetically unramified intermediate field of the separable closure. -/
theorem exists_finiteUnramified_isSplitTorus
    (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])))
    (hT : RelativeTorus.IsTorus T.toGrp) :
    ∃ E : IntermediateField F (SeparableClosure F), ∃ _ : FiniteDimensional F E,
      IsGalois F E ∧ E ≤ inertiaFixedField F ∧ ArithmeticUnramified F E ∧
        IsSplitTorus ((GroupScheme.baseChange
          (Spec.algebraMap ↥𝒪[F] (extensionIntegers F E))).obj T.toGrp) := by
  classical
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have hK : IsSplitTorus ((GroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))).obj T.toGrp) :=
    (hT.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))).isSplitTorus_of_henselian
      (k := IsLocalRing.ResidueField (fixedFieldIntegers F)) IsLocalRing.residue_surjective
  obtain ⟨I, hI, ⟨e⟩⟩ := hK
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of ↥𝒪[F])) I).X.hom :=
    isAffineHom_splitTorus _ I
  have : IsAffine (splitTorus (Spec (CommRingCat.of ↥𝒪[F])) I).X.left :=
    isAffine_of_isAffineHom (splitTorus (Spec (CommRingCat.of ↥𝒪[F])) I).X.hom
  have : Smooth (splitTorus (Spec (CommRingCat.of ↥𝒪[F])) I).X.hom := smooth_splitTorus I
  let e' := e ≪≫ (splitTorus.baseChangeIso (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)) I).symm
  let D := Descent.FiniteCoefficient.isomorphismModel ↥𝒪[F] (fixedFieldIntegers F) T.toGrp
    (splitTorus (Spec (CommRingCat.of ↥𝒪[F])) I) e'
  obtain ⟨E, hfin, hgal, hE, hunr, hle⟩ :=
    Descent.FiniteUnramified.exists_integerCoefficients F D.coefficients D.finite
  refine ⟨E, hfin, hgal, hE, hunr, ?_⟩
  have h1 : IsSplitTorus ((GroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[F] D.coefficients)).obj T.toGrp) :=
    ⟨I, hI, ⟨D.iso ≪≫ splitTorus.baseChangeIso _ I⟩⟩
  let φ : D.coefficients →ₐ[↥𝒪[F]] extensionIntegers F E :=
    (integerCoefficientsAlgHom F E hE).comp (Subalgebra.inclusion hle)
  let c : Spec (CommRingCat.of (extensionIntegers F E)) ⟶ Spec (CommRingCat.of D.coefficients) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hc : c ≫ Spec.algebraMap ↥𝒪[F] D.coefficients =
      Spec.algebraMap ↥𝒪[F] (extensionIntegers F E) := by
    dsimp only [c, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  exact IsSplitTorus.of_iso (Descent.pullbackComparison _ c _ hc T.toGrp).symm (h1.baseChange c)

end Langlands.GroupScheme.IntegralModel.UnramifiedTorusSplitting
