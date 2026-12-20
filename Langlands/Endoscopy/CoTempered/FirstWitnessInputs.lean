import Langlands.Endoscopy.CoTempered.FirstDerivative

/-! # Source inputs of the first derivative witness: Aubert duality and Casselman's criterion

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Lemma C.2.3 and Theorem C.1.3
(Casselman's criterion), as used in the proof of Lemma 7.2.3, p. 125. Both conditions concern
the real exponents `s` for which `ρ₀ ⊗ |det|^s ⊗ τ` occurs in a Jacquet module along a maximal
proper parabolic of a supplied parabolic system, with `ρ₀` unitarizable, irreducible and
supercuspidal.
-/

namespace Langlands.Endoscopy.CoTempered

universe u g r

/-- Every exponent of `π` along `C` occurs with the opposite sign for `π'`. This is the
consequence of Lemma C.2.3, `(D_ρ(π))^ = D_{ᶜρ^∨}(π̂)`, for `π' = π̂`, because
`ᶜ(ρ₀|·|^s)^∨ = ᶜρ₀^∨|·|^{-s}` with `ᶜρ₀^∨` again unitary. -/
def ClassicalParabolics.AubertExponentReflection {E : Type u} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : ClassicalParabolics E G) (T : LocalFieldData E) (π π' : SmoothRep.{0,g,r} ℂ G) :
    Prop :=
  ∀ s : ℝ, C.OccursTwist.{u,g,r} T π (fun _ _ => True) s →
    C.OccursTwist.{u,g,r} T π' (fun _ _ => True) (-s)

/-- Every exponent of `σ` along `C` is nonnegative. This is the supercuspidal part of
Casselman's criterion (Theorem C.1.3) for a tempered `σ`: the central character of
`ρ₀ ⊗ |det|^s` has exponent `k s` with `k > 0`. -/
def ClassicalParabolics.CasselmanNonnegative {E : Type u} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : ClassicalParabolics E G) (T : LocalFieldData E) (σ : SmoothRep.{0,g,r} ℂ G) : Prop :=
  ∀ s : ℝ, C.OccursTwist.{u,g,r} T σ (fun _ _ => True) s → 0 ≤ s

end Langlands.Endoscopy.CoTempered
