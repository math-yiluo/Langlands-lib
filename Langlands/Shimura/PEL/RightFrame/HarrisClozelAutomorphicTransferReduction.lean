import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeOccurrenceStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelOccurrenceTransfer
import Langlands.Shimura.PEL.RightFrame.HarrisSmallLevelFixedVector
import Langlands.Shimura.Unitary.SimilitudeRestrictionConstituentStatement
import Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentStatement
import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingStatement
import Langlands.Shimura.Unitary.CohomologicalFinitePartConjugationStatement
import Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements
import Langlands.Shimura.Unitary.UnitaryGroupSchemeReductive

/-! # Reduction of Clozel's automorphic similitude transfer

`clozelAutomorphicSimilitudeTransfer_of_inputs` derives
`RightFrame.ClozelAutomorphicSimilitudeTransferStatement` for the Harris division datum from
Clozel's unitary descent, the rational cohomological similitude occurrence, the conjugation of
cohomological finite parts, three local statements on the unitary and similitude groups and
the existence of right-frame Kottwitz polynomials. See
`HarrisClozelAutomorphicTransferReduction.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.FiniteUnitary (IsSplitPlace IsDivisionAbove IsQuasiSplitAt)
open Langlands.Automorphic
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.HarrisClozel (divisionGroup IsClosedIrreducible IsDivisionLocalTransfer
  IsSplitLocalTransfer IsInfiniteTransfer IsInvolutionStable)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization F m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace F} (π : LocalRealization F m p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

set_option hygiene false in
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option allowUnsafeReducibility true in
attribute [local irreducible] Langlands.Shimura.HarrisClozel.divisionGroup

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
/-- **Reduction of Clozel's automorphic similitude transfer.** Clozel's unitary descent
(`ClozelUnitaryDescentStatement`), the rational cohomological similitude occurrence
(`ClozelSimilitudeOccurrenceStatement`), the conjugation of cohomological finite parts
(`CohomologicalFinitePartConjugationStatement`), the restriction constituents, the uniqueness
of the finite constituents of a closed irreducible summand, the restricted spherical matching
and the existence of right-frame Kottwitz polynomials imply
`ClozelAutomorphicSimilitudeTransferStatement D C`. -/
theorem clozelAutomorphicSimilitudeTransfer_of_inputs
    (hDesc : ClozelUnitaryDescentStatement D C)
    (hOcc : ClozelSimilitudeOccurrenceStatement D C)
    (hConj : D.CohomologicalFinitePartConjugationStatement C)
    (hRes : D.SimilitudeRestrictionConstituentStatement)
    (hUniq : HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ
      D.rationalUnitaryGroupScheme)
    (hMatch : D.UnitaryRestrictedSphericalMatchingStatement)
    (hFrame : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
      D.toSecondKindInvolution (r + 1) hΦ) :
    ClozelAutomorphicSimilitudeTransferStatement D C := by
  intro _ _ _ hdiv hrank v₀ hsplit hdivAbove hqs S P w hw hreg hcsd hloc χ hχ hSχ b hb
    G w' hCST hG T hT hJL hInf hInv
  have hG₀ := D.rationalUnitaryGroupScheme_isConnectedReductive C
  obtain ⟨T₀, hT₀, hi, hii⟩ := hDesc hdiv hrank v₀ hsplit hdivAbove hqs S P w hw hreg hcsd hloc
    χ hχ hSχ b hb hCST hG T hT hJL hInf hInv hG₀
  obtain ⟨χInf, ⟨wt, hwt, hχwt⟩, hSinf⟩ :=
    (CuspidalOperatorRealization.isoClass_hasRegularHighestWeight_iff S).mp hreg
  obtain ⟨K, _, _, j, V, _, _, πf, W, _, _, _, ρ, hadm, hirrC, hρirr, hρreg, hcoh, hω, hlocal⟩ :=
    hOcc hdiv hrank hCST hG₀ T₀ hT₀ wt hwt
      (fun W _ _ ξK ξ hξ => hii wt χInf hwt hχwt hSinf W ξK ξ hξ)
  let _ : Algebra K ℂ := j.toAlgebra
  obtain ⟨ω, hωalg, hω⟩ := hω
  have : Nontrivial V := by
    have hT : Nontrivial (ℂ ⊗[K] V) := by
      have := (Representation.irreducible_iff_isSimpleModule_asModule
        ((Module.End.baseChangeHom K ℂ V).toMonoidHom.comp πf)).mp hirrC
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ D.rationalInvolution.FiniteAdelicPoints)
        (Representation.asModule ((Module.End.baseChangeHom K ℂ V).toMonoidHom.comp πf))
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨x, y, hxy⟩ := hT
    have h0 : (LinearMap.id : V →ₗ[K] V) = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    have hz : ∀ t : ℂ ⊗[K] V, t = 0 := fun t => by
      have h1 := congrArg (fun f => LinearMap.lTensor ℂ f t) h0
      rw [LinearMap.lTensor_id, LinearMap.lTensor_zero] at h1
      exact h1
    exact hxy ((hz x).trans (hz y).symm)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    exact pow_pos (Nat.zero_lt_of_lt D.rank_gt_one) _)
  obtain ⟨U, hfix⟩ := AlgebraInvolution.exists_smallLevel_fixedVector πf hadm.1
  have hj : clozelFrameEmbedding j = (starRingEnd ℂ).comp j := RingHom.ext fun _ => rfl
  refine ⟨K, inferInstance, inferInstance, clozelFrameEmbedding j, V, inferInstance,
    inferInstance, πf, W, inferInstance, inferInstance, inferInstance, ρ, U, ?_, hfix, ?_⟩
  · exact isClozelSimilitudeTransfer_of_occurrence D C hRes hUniq hMatch hFrame hCST hG₀ T₀ hT₀
      hrank P b hloc πf ρ U hadm hirrC hρirr hρreg ω hωalg hω hlocal hfix
      (hi (inverseOpposite U.obj))
  · rw [hj]
    exact hConj K j V πf W ρ r hcoh

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
