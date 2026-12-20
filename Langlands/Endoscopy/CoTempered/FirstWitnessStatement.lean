import Langlands.Endoscopy.CoTempered.FirstWitnessSpectrum

/-! # The first derivative witness of AGIKMS Lemma 7.2.3 for a Jacquet spectrum

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, proof of Lemma 7.2.3, p. 125. The
statement takes as hypotheses the cited results on the actual group: Lemma C.2.3 (Aubert
duality reverses exponents), Casselman's criterion (Theorem C.1.3), the good-parity support of
the tempered dual, the first claim of Theorem C.4.3, the packet calculation of Theorem C.4.3 at
blocks of multiplicity one, and the identification of the first Jacquet operator with actual
Jacquet occurrence. The decomposition of supercuspidal representations of `GL_k(E)` into a
unitary part and a determinant twist is not a hypothesis.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u g r i o w v a ti tj tk

section Premises
variable {E : Type u} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Good-parity support of a tempered representation with parameter `φ`: every unitary
supercuspidal twist `ρ₀|det|^s` occurring in a Jacquet module of `σ` along a maximal parabolic
is attached to a class `b` of a block of `φ`, with `2s` an integer. -/
def ClassicalParabolics.GoodParitySupport (C : ClassicalParabolics E G) (T : LocalFieldData E)
    (σ : SmoothRep.{0,g,r} ℂ G)
    {W : Type w} (attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop)
    (φ : Multiset (W × ℕ)) : Prop :=
  ∀ s : ℝ, C.OccursTwist T σ (fun _ _ => True) s →
    ∃ b, (∃ d, (b, d) ∈ φ) ∧ C.OccursTwist T σ (attached b) s ∧ ∃ m : ℤ, 2 * s = m

/-- The first claim of Theorem C.4.3: if `ρ|·|^x` with `x = (d - 1)/2 > 0` occurs in a Jacquet
module of the tempered `σ`, then `ρ ⊠ S_d` is a block of its parameter `φ`. -/
def ClassicalParabolics.FirstClaim (C : ClassicalParabolics E G) (T : LocalFieldData E)
    (σ : SmoothRep.{0,g,r} ℂ G)
    {W : Type w} (attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop)
    (φ : Multiset (W × ℕ)) : Prop :=
  ∀ b (d : ℕ), 2 ≤ d → C.OccursTwist T σ (attached b) (((d : ℝ) - 1) / 2) → (b, d) ∈ φ

end Premises

/-- AGIKMS Lemma 7.2.3, first step, for the derivative system of a Jacquet spectrum `Y`:
if the inducing representation `π₀` is not almost supercuspidal and `rep` realizes the
tempered dual `σ` with parameter `φ₀`, then some block `(ρ, l)`, `l ≥ 2`, of `σ` has nonzero
full derivative when its multiplicity is one. -/
def FirstWitnessStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W)
    (E : Type u) [Field E] [t : TopologicalSpace E] (T : LocalFieldData E), T.topology = t →
    ∀ (C : ClassicalParabolics E X.D.G₀) (Y : JacquetSpectrum.{w,v,a} W) (σ : Y.Rep)
      (rep : SmoothRep.{0,g,r} ℂ X.D.G₀)
      (attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop),
      Y.param σ = X.φ₀ →
      (∀ s, C.OccursTwist T X.D.π₀ (fun _ _ => True) s →
        C.OccursTwist T rep (fun _ _ => True) (-s)) →
      (∀ s, C.OccursTwist T rep (fun _ _ => True) s → 0 ≤ s) →
      C.GoodParitySupport T rep attached X.φ₀ →
      C.FirstClaim T rep attached X.φ₀ →
      (∀ ρ d, 2 ≤ d → (ρ, d) ∈ Y.param σ → (Y.param σ).count (ρ, d) = 1 →
        Nonempty (Y.Top.{w,v,a,ti,tj,tk} σ ρ d)) →
      Y.DetectsFirst σ C T attached rep →
      ¬IsAlmostSupercuspidal C X.D.π₀ →
      FirstDerivativeWitness Y.system σ

end Langlands.Endoscopy.CoTempered
