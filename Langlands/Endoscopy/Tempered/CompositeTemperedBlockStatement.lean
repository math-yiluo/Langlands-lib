import Langlands.Endoscopy.Tempered.CompositeBlockStatement
import Langlands.BaseChange.ExternalTensorTwistedCharacter

/-! # Composite twisted endoscopic character identities for tempered parameters -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a a₀ e l b c k

/-- Descent of the composite identity along a twisted Levi of `GL_n(E)` whose factors are a
middle block `GL_{d none}(E)` and one block `GL_{d (some j)}(E)` for each exchanged pair.
Assume: the trace of `π(f) ∘ A` is the trace of the external tensor product of the `ρ i` with
the tensor endomorphism of the `C i` on `ct f` (twisted induction); `C` is the identity on the
pair blocks; on the middle block the composite matching relation of the datum `Q₀` computes the
trace of `ρ none (b) ∘ C none`; and whenever `f` matches a finite sum of tensors for the
datum `Q`, `ct f` is a finite sum of product tests whose middle factors are related by
`CompositeMatch Q₀ α₀` to values `z l`, and the value of the sum of tensors is the sum over `l`
of `z l` times the ordinary characters of the pair blocks (constant terms and stable induction).
Then every matching test has the composite value as its twisted trace, `CompositeMatch Q α` is
exact for `A`, and it is total when every test on the twisted GL coset matches some finite sum
of tensors. -/
def CompositeTemperedBlockStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym yp₀ ym₀ : Key K}
    (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
    (Q₀ : CompositeData.{u,v,w,i,g,r,o,a₀} B yp₀ ym₀)
    {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {κ : Type k} [Fintype κ] [DecidableEq κ] (n : ℕ) (d : Option κ → ℕ)
    [SecondCountableTopology (GeneralLinear n E)]
    [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    [∀ i, SecondCountableTopology (GeneralLinear (d i) E)]
    [∀ i, LocallyCompactSpace (GeneralLinear (d i) E)]
    [∀ i, TotallyDisconnectedSpace (GeneralLinear (d i) E)]
    [∀ i, MeasurableSpace (GeneralLinear (d i) E)] [∀ i, BorelSpace (GeneralLinear (d i) E)]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    (ν : ∀ i, Measure (GeneralLinear (d i) E)) [∀ i, (ν i).IsHaarMeasure]
    (α : GeneralLinear n E ≃ₜ* Q.glGroup.X) (α₀ : GeneralLinear (d none) E ≃ₜ* Q₀.glGroup.X)
    {V : Type b} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n E) V)
    (ha : IsAdmissible π) (A : Extension (glTwist σ n hσ) π)
    {U : Option κ → Type c} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (d i) E) (U i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (C : ∀ i, Module.End ℂ (U i))
    (ct : SchwartzBruhat (GeneralLinear n E) → SchwartzBruhat (∀ i, GeneralLinear (d i) E)),
    (∀ f, twistedDistribution μ π ha A.toLinearMap f =
      twistedDistribution (Measure.pi ν) (FiniteTensor.external ρ)
        (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map C) (ct f)) →
    (∀ j, C (some j) = 1) →
    (∀ b z, CompositeMatch Q₀ α₀ b z →
      twistedDistribution (ν none) (ρ none) (hρ none) (C none) b = z) →
    (∀ (f : SchwartzBruhat (GeneralLinear n E)) (m : ℕ)
      (hp : Fin m → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin m → B.S.ConnectedTest (B.P ym).group),
      Q.Matches (Hecke.TestFunction.pullback α.symm.toHomeomorph f) hp hm →
      ∃ (N : ℕ) (a : Fin N → ∀ i, SchwartzBruhat (GeneralLinear (d i) E)) (z : Fin N → ℂ),
        ct f = ∑ l, SchwartzBruhat.piTensor (a l) ∧
        (∀ l, CompositeMatch Q₀ α₀ (a l none) (z l)) ∧
        Q.value hp hm = ∑ l, z l *
          ∏ j, Character.distribution (ν (some j)) (ρ (some j)) (hρ (some j)) (a l (some j))) →
    (∀ (f : SchwartzBruhat (GeneralLinear n E)) (m : ℕ)
      (hp : Fin m → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin m → B.S.ConnectedTest (B.P ym).group),
      Q.Matches (Hecke.TestFunction.pullback α.symm.toHomeomorph f) hp hm →
      twistedDistribution μ π ha A.toLinearMap f = Q.value hp hm) ∧
    (∀ f z, CompositeMatch Q α f z → twistedDistribution μ π ha A.toLinearMap f = z) ∧
    ((∀ φ : SchwartzBruhat Q.glGroup.X, ∃ (m : ℕ)
        (hp : Fin m → B.S.ConnectedTest (B.P yp).group)
        (hm : Fin m → B.S.ConnectedTest (B.P ym).group), Q.Matches φ hp hm) →
      ∀ f, ∃ z, CompositeMatch Q α f z)

end Langlands.Endoscopy.Tempered
