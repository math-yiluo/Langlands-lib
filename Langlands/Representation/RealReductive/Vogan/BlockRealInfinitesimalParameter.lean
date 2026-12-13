import Langlands.Representation.RealReductive.Vogan.BlockRealCenterProjection
import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter
import Langlands.Representation.RealReductive.Instances.GLRealConnectedRealPointsProof
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.Archimedean.MatrixLeviLowestWeight
import Langlands.Representation.Archimedean.DiagonalEnvelopingFactors
import Langlands.Representation.Archimedean.UpperVermaCharacter

/-!
# Infinitesimal parameters of real block cohomological induction

The diagonal weight of the twisted coefficient gives the ambient
parameter by placing its entries in their original blocks and
subtracting the ambient half-sum of positive roots.
-/

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Archimedean.HarishChandraPair Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private character_eq_iff_ofFn add_common_shift_iff
  from Langlands.Representation.Archimedean.UpperVermaCharacter

universe w w'

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)

local notation "C𝔤" => LieEnvelopingEquiv.center
  (LieEnvelopingEquiv.enveloping (glRealPairedLieProduct σ hσ))

/-- The normalized ambient character in the paired real matrix coordinates.
The lower Verma polynomial is evaluated at `λ + ρ`. -/
def realPairedNormalizedCharacter (lam : Fin n → ℂ) : (glReal n).envelopingCenter →ₐ[ℂ] ℂ :=
  (matrixLeviDiagonalCharacter (fun _ : Unit => n) (fun _ i => lam i + rho n i)).comp
    (C𝔤).toAlgHom

private theorem singlePlaceDiagonalCharacter (lam : Fin n → ℂ) :
    (matrixLeviDiagonalCharacter (fun _ : Unit => n) (fun _ i => lam i)).comp
        (LieEnvelopingEquiv.center
          (LieEnvelopingEquiv.enveloping (unitMatrixLieEquiv n)).symm).toAlgHom =
      VermaShifted.character n lam := by
  ext z
  rw [AlgHom.comp_apply, matrixLeviDiagonalCharacter, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, diagonalCenterPolynomial_unit, MvPolynomial.aeval_eq_eval,
    MvPolynomial.eval_rename, VermaShifted.character_apply, VermaCentral.gamC_apply]
  rfl

/-- Normalized parameters give equal ambient characters exactly when
their coordinate lists are permutations. -/
theorem realPairedNormalizedCharacter_eq_iff (lam mu : Fin n → ℂ) :
    realPairedNormalizedCharacter σ hσ lam = realPairedNormalizedCharacter σ hσ mu ↔
      (List.ofFn lam).Perm (List.ofFn mu) := by
  let e := (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping
    (unitMatrixLieEquiv n)).symm).trans (C𝔤).symm
  have h (x : Fin n → ℂ) : (realPairedNormalizedCharacter σ hσ x).comp e.toAlgHom =
      VermaShifted.character n (fun i => x i + rho n i) := by
    ext z
    have he := AlgHom.congr_fun (singlePlaceDiagonalCharacter (fun i => x i + rho n i)) z
    change (matrixLeviDiagonalCharacter (fun _ : Unit => n) (fun _ i => x i + rho n i))
      (C𝔤 ((C𝔤).symm _)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact he
  have hEq : realPairedNormalizedCharacter σ hσ lam = realPairedNormalizedCharacter σ hσ mu ↔
      VermaShifted.character n (fun i => lam i + rho n i) =
        VermaShifted.character n (fun i => mu i + rho n i) := by
    rw [← h lam, ← h mu]
    constructor
    · exact fun he => congrArg (fun χ => χ.comp e.toAlgHom) he
    · intro he
      ext z
      obtain ⟨z, rfl⟩ := e.surjective z
      exact AlgHom.congr_fun he z
  rw [hEq, character_eq_iff_ofFn]
  have hShift (x : Fin n → ℂ) (i : Fin n) :
      x i + rho n i + (i.val : ℂ) = x i + ((n : ℂ) - 1) / 2 := by
    unfold rho
    ring
  simp only [hShift]
  exact add_common_shift_iff n lam mu _

variable (B : BlockShape n) (e : Fin n → ℤ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)

local notation "D" => blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade
local notation "C𝔩" => LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping D)
local notation "p" => blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade

/-- Transport a block diagonal character to the center of the actual Levi. -/
def blockRealLeviCharacter (μ : ∀ a : Unit × Fin B.length, Fin (B.size a.2) → ℂ) :
    Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ :=
  (matrixLeviDiagonalCharacter (blockRanks B Unit) μ).comp (C𝔩).symm.toAlgHom

/-- The normalized ambient parameter of a twisted Levi weight. -/
def blockRealInfinitesimalParameter (μ : ∀ a : Unit × Fin B.length, Fin (B.size a.2) → ℂ)
    (i : Fin n) : ℂ :=
  μ ((), (B.indexEquiv.symm i).1) (B.indexEquiv.symm i).2 - rho n i

local notation "χ" => blockRealLeviCharacter σ hσ B e Q hQ hProjection hGrade
local notation "λ₀" => blockRealInfinitesimalParameter B

/-- Restriction of the Levi character along the center projection has the
ambient normalized parameter given by the ordered diagonal blocks. -/
def BlockRealInfinitesimalParameterStatement : Prop :=
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  ∀ μ : ∀ a : Unit × Fin B.length, Fin (B.size a.2) → ℂ,
    ((χ μ).comp p) = realPairedNormalizedCharacter σ hσ (λ₀ μ)

theorem blockRealInfinitesimalParameter_eq :
    BlockRealInfinitesimalParameterStatement σ hσ B e Q hQ hProjection hGrade := by
  intro hUpper μ
  ext z
  have h : ∀ a : DiagonalCoordinate (blockRanks B Unit),
      (λ₀ μ) (blockDiagonalCoord B a).2 + rho n (blockDiagonalCoord B a).2 = μ a.1 a.2 := by
    intro a
    obtain ⟨⟨⟨⟩, j⟩, i⟩ := a
    change μ ((), (B.indexEquiv.symm (B.indexEquiv ⟨j, i⟩)).1)
      (B.indexEquiv.symm (B.indexEquiv ⟨j, i⟩)).2 - rho n (B.indexEquiv ⟨j, i⟩) +
        rho n (B.indexEquiv ⟨j, i⟩) = μ ((), j) i
    rw [B.indexEquiv.symm_apply_apply, sub_add_cancel]
  change MvPolynomial.aeval (fun a : DiagonalCoordinate (blockRanks B Unit) => μ a.1 a.2)
      (diagonalCenterPolynomial (blockRanks B Unit) ((C𝔩).symm (p z))) =
    MvPolynomial.aeval (fun a : DiagonalCoordinate (fun _ : Unit => n) =>
        (λ₀ μ) a.2 + rho n a.2) (diagonalCenterPolynomial (fun _ : Unit => n) (C𝔤 z))
  rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval,
    (blockRealCenterProjection_eq σ hσ B e Q hQ hProjection hGrade hUpper z).2,
    MvPolynomial.eval_rename]
  exact congrArg (fun w => MvPolynomial.eval w _) (funext fun a => (h a).symm)

include hQ hProjection hGrade in
/-- The parameter formula for a witnessed cohomologically induced module,
from the central character of its already determinant-twisted coefficient. -/
theorem blockRealCohomologicalInfinitesimalCharacter
    (hUpper : ∀ i j, blockIndex B i < blockIndex B j → e j < e i)
    (μ : ∀ a : Unit × Fin B.length, Fin (B.size a.2) → ℂ) (d : ℕ)
    (W : ModuleRep.{0, 0, w} Q.parabolicPair)
    (H : ModuleRep.{0, 0, w'} (glReal n).harishChandraPair)
    (hNil : ∀ X ∈ Q.nilradical, W.lieAction X = 0)
    (hW : HasSpecifiedInfinitesimalCharacter Q.levi.group (W.lieAction.comp Q.leviToLie) (χ μ))
    (hH : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap d W H) :
    HasSpecifiedInfinitesimalCharacter (glReal n) H.lieAction
      (realPairedNormalizedCharacter σ hσ (λ₀ μ)) := by
  obtain ⟨C, ε, hε, hH⟩ := hH
  have hInner := connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)
  have hC := VoganThetaParabolic.thetaParabolicCoinductionCharacter _ _ (glReal n) hInner Q p
    (fun z => (blockRealCenterProjection_eq σ hσ B e Q hQ hProjection hGrade hUpper z).1)
    W C ε hε hNil (χ μ) hW
  rw [← blockRealInfinitesimalParameter_eq σ hσ B e Q hQ hProjection hGrade hUpper μ]
  exact VoganThetaParabolic.zuckermanInfinitesimalCharacter _ _ (glReal n) hInner Q d C H _ hH hC

end Langlands.RealReductive
