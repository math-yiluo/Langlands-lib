import Langlands.Endoscopy.CoTempered.FirstDerivative
import Langlands.Endoscopy.CoTempered.JacquetSpectrum

/-! # The first derivative witness for a Jacquet spectrum

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, proof of Lemma 7.2.3, p. 125, with
Definition C.2.1 and Theorem C.4.3. For the derivative system `X.system` of a Jacquet spectrum
`X`, the multiplicity-one clause of `FirstWitnessRealization` follows from the packet
calculation `JacquetSpectrum.Top` at the block and from detection of actual Jacquet occurrence
by the first Jacquet operator.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u g r i o w v a ti tj tk

section Detection
variable {W : Type w} {E : Type u} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The first Jacquet operator at the blocks of `σ` detects actual occurrence: for a block
`(ρ, d)` of `σ` with `d ≥ 2`, the image of the label of `σ` under `jac ρ d` is nonzero exactly
when `ρ₀|det|^x ⊗ τ` occurs in the normalized Jacquet module of the actual representation `π`
along a maximal proper parabolic of `C`, for a unitary supercuspidal `ρ₀` attached to `ρ` and
`x = (d - 1) / 2`. This is Definition C.2.1 of the first derivative `D_{ρ|·|^x}` read in the
coordinates of `X`. -/
def JacquetSpectrum.DetectsFirst (X : JacquetSpectrum.{w,v,a} W) (σ : X.Rep)
    (C : ClassicalParabolics E G) (T : LocalFieldData E)
    (attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop)
    (π : SmoothRep.{0,g,r} ℂ G) : Prop :=
  ∀ ρ d, 2 ≤ d → (ρ, d) ∈ X.param σ →
    (X.jac ρ d (Finsupp.single (X.code σ) 1) ≠ 0 ↔
      C.OccursTwist T π (attached ρ) (((d : ℝ) - 1) / 2))

end Detection

namespace JacquetSpectrum
variable {W : Type w} [DecidableEq W] {X : JacquetSpectrum.{w,v,a} W} {σ : X.Rep} {ρ : W}
    {d : ℕ}

/-- At multiplicity one the full derivative of `X.system` is nonzero exactly when the first
Jacquet operator does not kill the label of `σ`. -/
theorem system_deriv_ne_none_iff (D : X.Top.{w,v,a,ti,tj,tk} σ ρ d)
    (h1 : (X.param σ).count (ρ, d) = 1) :
    X.system.deriv ρ d σ ≠ none ↔ X.jac ρ d (Finsupp.single (X.code σ) 1) ≠ 0 := by
  rw [Ne, D.none_iff, power, h1, pow_one]

end JacquetSpectrum

variable {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
    {E : Type u} [Field E] [TopologicalSpace E] {C : ClassicalParabolics E X.D.G₀}

/-- A `FirstWitnessRealization` for `X.system` of a Jacquet spectrum. The clause `deriv` is
derived from the packet calculation `Top` at the blocks of multiplicity one and from
`JacquetSpectrum.DetectsFirst`; the other clauses are supplied. -/
def FirstWitnessRealization.ofSpectrum (Y : JacquetSpectrum.{w,v,a} W) (σ : Y.Rep)
    (T : LocalFieldData E) (rep : SmoothRep.{0,g,r} ℂ X.D.G₀) (param : Y.param σ = X.φ₀)
    (attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop)
    (twist : ∀ k, 0 < k → ∀ ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear k E), ρ.IsIrreducible →
      GeneralLinear.IsSupercuspidal ρ.representation →
      ∃ (ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear k E)) (s : ℝ), ρ₀.IsIrreducible ∧
        GeneralLinear.IsSupercuspidal ρ₀.representation ∧ IsUnitarizable ρ₀.representation ∧
        IsDetTwist T ρ.representation ρ₀.representation s)
    (aubert : ∀ s, C.OccursTwist T X.D.π₀ (fun _ _ => True) s →
      C.OccursTwist T rep (fun _ _ => True) (-s))
    (casselman : ∀ s, C.OccursTwist T rep (fun _ _ => True) s → 0 ≤ s)
    (goodParity : ∀ s, C.OccursTwist T rep (fun _ _ => True) s →
      ∃ b, (∃ d, (b, d) ∈ X.φ₀) ∧ C.OccursTwist T rep (attached b) s ∧ ∃ m : ℤ, 2 * s = m)
    (support : ∀ b (d : ℕ), 2 ≤ d → C.OccursTwist T rep (attached b) (((d : ℝ) - 1) / 2) →
      (b, d) ∈ X.φ₀)
    (top : ∀ ρ d, 2 ≤ d → (ρ, d) ∈ Y.param σ → (Y.param σ).count (ρ, d) = 1 →
      Nonempty (Y.Top.{w,v,a,ti,tj,tk} σ ρ d))
    (detects : Y.DetectsFirst σ C T attached rep) :
    FirstWitnessRealization X E C Y.system σ where
  T := T
  rep := rep
  param := param
  attached := attached
  twist := twist
  aubert := aubert
  casselman := casselman
  goodParity := goodParity
  support := support
  deriv b d hd hm h1 :=
    ((JacquetSpectrum.system_deriv_ne_none_iff (top b d hd hm h1).some h1).trans
      (detects b d hd hm))

end Langlands.Endoscopy.CoTempered
