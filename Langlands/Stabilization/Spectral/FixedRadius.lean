import Langlands.TraceFormula.TwistedDiscrete.LabelTraceBound
import Langlands.Stabilization.Spectral.SelectionAgreement

/-! # Fixed-radius sums indexed by outside Hecke characters -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

universe u v w

/-- Attach exactly the double-coset values on the away group and zero elsewhere. -/
def heckeLabel {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (V : Finset (Langlands.Global.FinitePlace F)) (K : CompactOpenLevel (awayPoints F G V))
    (a : CanonicalInfinitesimalCharacter F G hsmooth ×
      (LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ)) : Label F G hsmooth :=
  ⟨a.1, awayHeckeValue (awayPoints F G V) K a.2⟩

/-- The joint label bound implies absolute convergence and the fixed-radius expansion
over pairs of infinitesimal and outside Hecke characters. -/
def FixedRadiusStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (K : CompactOpenLevel (awayPoints F G V))
    (_ : K.subgroup.map (awayPoints F G V).subtype = CanonicalSelectedTrace.outside (G := G) L V)
    (pairs : Set (CanonicalInfinitesimalCharacter F G hsmooth ×
      (LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ)))
    {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Datum hG A) {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
    {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)]
    {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
      (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
    [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
    {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))),
    let label := heckeLabel hsmooth V K
    Function.Injective label ∧
    (LabelTraceBound (label '' pairs) L V B P hf →
      ∀ (radius : CanonicalInfinitesimalCharacter F G hsmooth → ℝ) (t : ℝ),
        let term := fun i : {a // a ∈ pairs ∧ radius a.1 = t} =>
          coefficient (label i.val) L V B P hf 0
        Summable (fun i => ‖term i‖) ∧
          HasSum term (atRadius L V B P hf (label '' pairs) radius t))

end Langlands.Stabilization.Spectral
