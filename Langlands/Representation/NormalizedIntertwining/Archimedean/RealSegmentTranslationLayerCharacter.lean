import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerFactors
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryInfinitesimalParameter

/-!
# Infinitesimal characters of cohomologically induced translation factors

Transport the factor calculation to the actual Levi and insert the result in
the ambient infinitesimal parameter for a paired real parabolic.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe w w'

variable {n p m : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (B : BlockShape n) (r : ℤ)
  (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)

local notation "L" => realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "N" => blockRanks B Unit
local notation "D" => blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade
local notation "J" => {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}

private theorem translationLeviUnit (a : DiagonalCoordinate N) :
    Q.leviToLie (D (glBasis ℂ N ⟨a.1, a.2, a.2⟩)) = d (Pi.single (B.index a.1.2 a.2) 1) := by
  obtain ⟨⟨⟨⟩, b⟩, k⟩ := a
  apply Subtype.ext
  apply (glRealPairedLieMatrix σ hσ).injective
  change glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion
      (D (glBasis ℂ N ⟨((), b), k, k⟩))) =
    glRealPairedLieMatrix σ hσ ((glRealPairedLieMatrix σ hσ).symm
      (Matrix.diagonal (Pi.single (B.index b k) 1)))
  rw [LieEquiv.apply_symm_apply, (blockRealLeviLie B σ hσ e Q hQ hProjection hGrade).1,
    blockMatrixInclusion_basis, glBasis_apply, Matrix.diagonal_single]
  change Pi.single (M := fun _ : Unit => Matrix (Fin n) (Fin n) ℂ) ()
    (Matrix.single (B.index b k) (B.index b k) 1) () = _
  rw [Pi.single_eq_same]

/-- The parameter of a coordinate of the translation coefficient, with the
block scalar including the twist of the inducing module. -/
def realSegmentTranslationParameter (c : Fin B.length → ℂ) (v : TranslationTensorIndex n p m)
    (i : Fin n) : ℂ :=
  c (blockIndex B i) + (translationIndexWeight v i : ℂ) - rho n i

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- The normalized ambient character of a cohomologically induced factor
is given by a single coordinate of the layer, increasing within each block. -/
def RealSegmentTranslationLayerCharacterStatement (c : Fin B.length → ℂ)
    (W : ModuleRep.{0, 0, w} Q.parabolicPair) [FiniteDimensional ℂ W.Space] [Nontrivial W.Space]
    (i : S →ₗ[ℂ] (L).Space) (q : S →ₗ[ℂ] W.Space) : Prop :=
  (∀ a b, e a = e b ↔ blockIndex B a = blockIndex B b) →
  (∀ a b, blockIndex B a < blockIndex B b → e b < e a) →
  Function.Injective i → Function.Surjective q →
  (∀ a x, ∃ y, i y = (L).lieAction (d (Pi.single a 1)) (i x) ∧
    q y = W.lieAction (d (Pi.single a 1)) (q x) - c (blockIndex B a) • q x) →
  (∀ X ∈ Q.nilradical, W.lieAction X = 0) →
  (∃ χ, HasSpecifiedInfinitesimalCharacter Q.levi.group (W.lieAction.comp Q.leviToLie) χ) →
  ∃ v : J, (∀ a, Monotone fun j => translationIndexWeight v.val (B.index a j)) ∧
    ∀ (k : ℕ) (H : ModuleRep.{0, 0, w'} (glReal n).harishChandraPair),
      IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap k W H →
      HasSpecifiedInfinitesimalCharacter (glReal n) H.lieAction
        (realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v.val))

set_option maxHeartbeats 1600000 in
theorem realSegmentTranslationLayerCharacter (c : Fin B.length → ℂ)
    (W : ModuleRep.{0, 0, w} Q.parabolicPair) [FiniteDimensional ℂ W.Space] [Nontrivial W.Space]
    (i : S →ₗ[ℂ] (L).Space) (q : S →ₗ[ℂ] W.Space) :
    RealSegmentTranslationLayerCharacterStatement.{w, w', _} e σ hσ he Q hQ hProjection B r c W i q := by
  intro hGrade hUpper hi hq hLift hNil hW
  obtain ⟨χ, hχ⟩ := hW
  let π := W.lieAction.comp Q.leviToLie
  let D₁ := blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade
  let C₁ := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping D₁)
  have hact : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ N)),
       lift ℂ (π.comp (D₁).toLieHom) z.val = (χ.comp (C₁).toAlgHom) z • 1 := by
    intro z
    rw [← lift_enveloping_apply]
    exact (hχ (C₁ z)).trans (Algebra.algebraMap_eq_smul_one _)
  have hfac := realSegmentTranslationLayerFactors (p := p) (m := m) e σ hσ he Q hQ hProjection B r
    c (π.comp (D₁).toLieHom) (χ.comp (C₁).toAlgHom) i q hi hq (by
      intro a x
      obtain ⟨y, hy, hq'⟩ := hLift (B.index a.1.2 a.2) x
      refine ⟨y, hy, ?_⟩
      change q y = W.lieAction (Q.leviToLie (D₁ _)) (q x) - _
      rw [translationLeviUnit, hq', blockIndex_index]) hact
  obtain ⟨v, μ, hmono, hμ, hchar⟩ := hfac
  refine ⟨v, ?_, ?_⟩
  · intro a j k hjk
    have h := hmono ((), a) hjk
    simpa only [hμ, Complex.add_re, Complex.ofReal_re, add_le_add_iff_left] using h
  · intro k H hH
    have hlevi : χ = blockRealLeviCharacter σ hσ B e Q hQ hProjection hGrade μ := by
      ext z
      have h := AlgHom.congr_fun hchar ((C₁).symm z)
      exact (congrArg (fun t => χ t) (C₁.apply_symm_apply z)).symm.trans h
    rw [hlevi] at hχ
    have hparam : blockRealInfinitesimalParameter B μ = realSegmentTranslationParameter B c v.val := by
      funext a
      unfold blockRealInfinitesimalParameter realSegmentTranslationParameter
      rw [hμ, show B.index (B.indexEquiv.symm a).1 (B.indexEquiv.symm a).2 = a from
        B.indexEquiv.apply_symm_apply a]
      rfl
    rw [← hparam]
    exact blockRealCohomologicalInfinitesimalCharacter σ hσ B e Q hQ hProjection hGrade hUpper
      μ k W H hNil hχ hH

#check RealSegmentTranslationLayerCharacterStatement
end Langlands.NormalizedIntertwining.Archimedean
