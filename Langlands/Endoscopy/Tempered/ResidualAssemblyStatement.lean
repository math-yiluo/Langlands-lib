import Langlands.Endoscopy.Tempered.ResidualSlotStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis
open scoped Classical

universe u v w i g r o a j t m y

/-- The residual hypothesis in Levi coordinates from a full packet
and splittings of its restrictions. The coefficients are computed on
the given summands, before choosing any extensions. -/
def ResidualAssemblyStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi) (allowed : ℕ → Prop),
    (∀ y : Key K, y.G = M.residual → y.G.Smaller G → y.G.Tempered y.ψ → D.ECR2 y) →
    ∀ (x : Key K), x.G = M.residual → 0 < x.G.degree → x.G.Tempered x.ψ →
    B.Paired x → (B.P x).sArthur = 0 → (B.packet x).MultiplicityFree →
    Function.Injective (B.packet x).pairing →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X), ResidualComponent B x s ε →
    (∀ f : B.S.Test (B.P x).group, B.S.Support (B.P x) s f →
      ∃ (n : ℕ) (y : Fin n → (D.E x s).Tests), (n = 1 ∨ allowed n) ∧
        ECR.Parabolic.MatchesSum (D.E x s) f y) →
    ∀ [LocallyCompactSpace (residualGroup B x)] [MeasurableSpace (residualGroup B x)]
      [BorelSpace (residualGroup B x)] (ν : Measure (residualGroup B x)) [ν.IsHaarMeasure],
    ν = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) →
    ∀ (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ),
    (ε ≠ 1 → ∃ (L : Subgroup (B.group x).X) (ξ : L →* ℂˣ) (h : L →* U),
      Function.Surjective h ∧ (∀ n, ((h n : residualGroup B x) : (B.group x).X) = n) ∧
      (∀ n, χ (h n) = ξ n) ∧ DetectsOuterGeneric B x D s ε L ξ) →
    (∀ b, IsAdmissible (residualRep B x b)) →
    ∀ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
      {J : Type j} [Fintype J] [DecidableEq J]
      {V : J → Type r} [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
      (tag : ∀ b, (S b).I → J) (label : J → ConnectedElements B x → ℂ),
    (∀ d, IsAdmissible (ρ d)) → (∀ d, ∃ b k, tag b k = d) →
    (∀ b k, Nonempty (((S b).rep k).Equiv (ρ (tag b k)))) →
    (∀ b k z, label (tag b k) z = B.sign x b z.val) →
    Generic.SmoothStrong U χ ρ label →
    ∀ {H : Type m} [Group H] [TopologicalSpace H] [MeasurableSpace H]
      (μ : Measure H) (η : H ≃* H) (N : Subgroup H) (ψ : N →* ℂˣ)
      (β : H ≃ₜ* residualGroup B x) (axis : U →* N),
    μ.map β = ν →
    (∀ h, (β (η h) : (B.group x).X) = ε * (β h : (B.group x).X) * ε⁻¹) →
    (∀ u, β (axis u) = (u : residualGroup B x)) → (∀ u, ψ (axis u) = χ u) →
    ∀ {X : J → Type y} [∀ d, AddCommGroup (X d)] [∀ d, Module ℂ (X d)]
      (π : ∀ d, Representation ℂ H (X d)),
    (∀ d, Nonempty ((π d).Equiv ((ρ d).comp β.toMonoidHom))) →
    IsResidualSlot.{u,v,w,i,g,r,o,a,j,t,m,y} B D M allowed μ η N ψ π
      (fun d => (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
        ∑ b, ∑ k : (S b).I, if tag b k = d then (1 : ℂ) else 0)
      (fun f z => ResidualMatch B x D allowed s ε
        (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z)

end Langlands.Endoscopy.Tempered
