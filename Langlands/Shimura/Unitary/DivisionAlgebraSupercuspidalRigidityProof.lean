import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessCore
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityStatement
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalMultiplicityOneStatement

/-! # Rigidity and multiplicity one for the supercuspidal division class

`divisionAlgebraSupercuspidalRigidity_of_inputs` and
`divisionAlgebraSupercuspidalMultiplicityOne_of_inputs` derive
`DivisionAlgebraSupercuspidalRigidityStatement` and
`DivisionAlgebraSupercuspidalMultiplicityOneStatement` from
`divisionAlgebraSupercuspidalUniqueness_of_inputs`. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary Langlands.TraceFormula
open Langlands.JacquetLanglands

namespace Langlands.Shimura.HarrisClozel

/-- A finite constituent of a representation of the adelic points is a finite constituent of
every equivalent representation. -/
theorem isFiniteConstituent_of_equiv {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ (AdelicGroupPoints F G) V}
    {ρ' : Representation ℂ (AdelicGroupPoints F G) V'} (e : Representation.Equiv ρ ρ')
    {p : Langlands.Global.FinitePlace F} {X : ModuleCat ℂ}
    {τ : Representation ℂ (PlaceGroupPoints F G (.inr p)) X}
    (h : IsFiniteConstituent ρ p X τ) : IsFiniteConstituent ρ' p X τ := by
  obtain ⟨hI, hA, f, hf⟩ := h
  refine ⟨hI, hA, ⟨e.toLinearMap ∘ₗ f.toLinearMap, fun g => LinearMap.ext fun x => ?_⟩,
    fun a b hab => hf (e.toLinearEquiv.injective hab)⟩
  change e (f (τ g x)) = ρ' (AdelicGroupPoints.ofPlace F G (.inr p) g) (e (f x))
  have h1 : f (τ g x) = ρ (AdelicGroupPoints.ofPlace F G (.inr p) g) (f x) :=
    LinearMap.congr_fun (f.isIntertwining' g) x
  rw [h1]
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' _) (f x)

/-- **Rigidity, from the comparison.** `DivisionAlgebraSupercuspidalRigidityStatement` follows
from the normalized range comparison, the spectral expansion of the cuspidal `L²([GL_n])`, the
exact restricted trace factorization, `DivisionOutsideComponentsPlaceLevelStatement`, the local
genericity of cuspidal summands, the archimedean statements, the supercuspidal coefficient trace
relation and the local correspondence. -/
theorem divisionAlgebraSupercuspidalRigidity_of_inputs
    (hGT : DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement)
    (hsplit : GeneralLinearCuspidalTestSpectralExpansionStatement)
    (hfact : GroupSchemeL2ExactRestrictedTraceFactorizationStatement)
    (hL : DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement)
    (hgen : GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hNM : SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0}) :
    DivisionAlgebraSupercuspidalRigidityStatement := by
  intro F A _ _ _ _ _ r hcen hunit hAn v w hdat hCST hD T T' hT hTsc hT' hT'sc hbad
  obtain ⟨bad, hbad⟩ := hbad
  exact (divisionAlgebraSupercuspidalUniqueness_of_inputs hGT hsplit hfact hL hgen harch htc hNM
    hJL F A r hcen hunit hAn v w hdat hCST hD).1 T T' hT hTsc hT' hT'sc bad hbad

/-- **Multiplicity one, from the comparison.** `DivisionAlgebraSupercuspidalMultiplicityOneStatement`
follows from the same inputs: a closed irreducible subrepresentation equivalent to a member of the
class is in the class and has the same finite constituents, so rigidity applies with no
exceptional place. -/
theorem divisionAlgebraSupercuspidalMultiplicityOne_of_inputs
    (hGT : DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement)
    (hsplit : GeneralLinearCuspidalTestSpectralExpansionStatement)
    (hfact : GroupSchemeL2ExactRestrictedTraceFactorizationStatement)
    (hL : DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement)
    (hgen : GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hNM : SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0}) :
    DivisionAlgebraSupercuspidalMultiplicityOneStatement := by
  intro F A _ _ _ _ _ r hcen hunit hAn v w hdat hCST hD T T' hT hTsc hT' he
  obtain ⟨e, -⟩ := he
  have core := divisionAlgebraSupercuspidalUniqueness_of_inputs hGT hsplit hfact hL hgen harch
    htc hNM hJL F A r hcen hunit hAn v w hdat hCST hD
  have hT'sc : IsSupercuspidalDivisionSummand A r v T' := by
    obtain ⟨X, Y, ρ, τ, hsc, hτ, hdl⟩ := hTsc
    exact ⟨X, Y, ρ, τ, hsc, isFiniteConstituent_of_equiv e hτ, hdl⟩
  refine core.1 T T' hT hTsc hT' hT'sc ∅ fun p _ => ?_
  obtain ⟨Z, ζ, hζ⟩ := core.2 T hT p
  exact ⟨Z, ζ, hζ, isFiniteConstituent_of_equiv e hζ⟩

end Langlands.Shimura.HarrisClozel
