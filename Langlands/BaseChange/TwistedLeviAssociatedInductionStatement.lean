import Langlands.BaseChange.RelativeCuspidalInduction
import Langlands.Representation.CuspidalSupport.LeviDefinitions

/-!
# Twisted traces of normalized induction from associated Levi factors

The identity `i_{G N(w)} ∘ w = i_{G M(w)}` used in the proof of Rogawski (1988), Lemma 8.2,
after Bernstein–Deligne–Kazhdan (1986), §5.4, Lemma (iii), for the Levi product
`G = ∏ᵢ GL_{Bᵢ}(E)` over a cyclic extension `E/F` with the entrywise action of `σ`, in the
form of an equality of twisted distributions. Stated as a proposition, not proved here. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory
open scoped MonoidAlgebra

/-- The normalized inductions of a finite-length admissible σ-pair from two
associated refinements of a product Levi have equal twisted distributions.
Normalize each action by its own relative half modulus, and transport the
source coefficient to the target by inverse Weyl conjugation. The inducing
σ-intertwiners on the two sides have the same underlying linear map as the
source σ-intertwiner. -/
def TwistedLeviAssociatedInductionStatement.{u', v', z'} : Prop :=
  ∀ (F : Type u') [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (p : ℕ) [Fact p.Prime] (D : PadicField.{v'} p) [Algebra F D.Carrier]
    (T : D.TopologicalData),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)
      (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (n : ℕ) (B : BlockShape n) (Q S : BlockRefinement B)
      (w : Equiv.Perm (Fin n)) (_hwB : w ∈ blockWeyl B)
      (hw : CuspidalSupport.ConjugatesLevi (F := D.Carrier)
        (B.flatten Q) (B.flatten S) w),
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    ∀ [TotallyDisconnectedSpace (B.Levi D.Carrier)] [MeasurableSpace (B.Levi D.Carrier)]
      [BorelSpace (B.Levi D.Carrier)] (μ : Measure (B.Levi D.Carrier)) [μ.IsHaarMeasure]
      (V : Type z') [AddCommGroup V] [Module ℂ V],
    let M := B.flatten Q
    let N := B.flatten S
    ∀ (ρ : Representation ℂ (M.Levi D.Carrier) V), IsAdmissible ρ →
      IsFiniteLength ℂ[M.Levi D.Carrier] ρ.asModule →
    ∀ (a : ρ.Equiv (ρ.comp (leviAut σ M).toMonoidHom)),
    let e := CuspidalSupport.leviConjugation M N w hw
    let ξ := twist (relativeLeviHalfModulus T B Q) ρ
    let ψ := twist (relativeLeviHalfModulus T B S) (ρ.comp e.symm.toMonoidHom)
    let I := smoothInduced (relParabolic D.Carrier B M) (ξ.comp (relProjection D.Carrier B M))
    let J := smoothInduced (relParabolic D.Carrier B N) (ψ.comp (relProjection D.Carrier B N))
    ∀ (b : ξ.Equiv (ξ.comp (leviAut σ M).toMonoidHom))
      (c : ψ.Equiv (ψ.comp (leviAut σ N).toMonoidHom)),
      (∀ x, b x = a x) → (∀ x, c x = a x) →
    ∀ (hI : IsAdmissible I) (hJ : IsAdmissible J),
      twistedDistribution μ I hI (relInducedSigmaIntertwiner σ B M ξ b).toLinearMap =
        twistedDistribution μ J hJ (relInducedSigmaIntertwiner σ B N ψ c).toLinearMap

end Langlands.BaseChange.TwistedLeviPaleyWiener
