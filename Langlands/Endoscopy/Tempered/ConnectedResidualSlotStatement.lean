import Langlands.Endoscopy.Tempered.ResidualAssemblyStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t m y

/-- A connected component parameter needs only the sign on each generic
model. Several models in one outer orbit may have Whittaker functionals.
Both their traces are retained in the sum on unaveraged tests. -/
def ConnectedResidualSlotStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi) (allowed : ℕ → Prop),
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G → q.G.Tempered q.ψ → D.ECR2 q) →
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G → q.G.Tempered q.ψ →
      ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet q) (D.E q z) n) →
    ∀ (x : Key K), x.G = M.residual → 0 < x.G.degree → x.G.Tempered x.ψ →
    B.Paired x → (B.P x).sArthur = 0 →
    ∀ (s : ConnectedElements B x),
    (∀ f : B.S.Test (B.P x).group, B.S.Support (B.P x) s.val f →
      ∃ (n : ℕ) (y : Fin n → (D.E x s.val).Tests), (n = 1 ∨ allowed n) ∧
        ECR.Parabolic.MatchesSum (D.E x s.val) f y) →
    ∀ [LocallyCompactSpace (residualGroup B x)] [MeasurableSpace (residualGroup B x)]
      [BorelSpace (residualGroup B x)] (ν : Measure (residualGroup B x)) [ν.IsHaarMeasure],
    ν = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) →
    ∀ (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ),
    (∀ b, IsAdmissible (residualRep B x b)) →
    ∀ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
      {J : Type j} [Fintype J] [DecidableEq J]
      {V : J → Type r} [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
      (tag : ∀ b, (S b).I → J) (label : J → ℂ),
    (∀ d, IsAdmissible (ρ d)) → (∀ d, ∃ b k, tag b k = d) →
    (∀ b k, Nonempty (((S b).rep k).Equiv (ρ (tag b k)))) →
    (∀ b k, label (tag b k) = B.sign x b s.val) →
    (∀ d, Nontrivial (functionals U χ (ρ d)) → label d = 1) →
    ∀ {H : Type m} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
      (η : H ≃* H) (N : Subgroup H) (ψ : N →* ℂˣ)
      (β : H ≃ₜ* residualGroup B x) (axis : U →* N),
    μ.map β = ν → (∀ h, β (η h) = β h) →
    (∀ u, β (axis u) = (u : residualGroup B x)) → (∀ u, ψ (axis u) = χ u) →
    ∀ {X : J → Type y} [∀ d, AddCommGroup (X d)] [∀ d, Module ℂ (X d)]
      (π : ∀ d, Representation ℂ H (X d)) (ha : ∀ d, IsAdmissible (π d)),
    (∀ d, Nonempty ((π d).Equiv ((ρ d).comp β.toMonoidHom))) →
    let c := fun d => (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
      ∑ b, ∑ k : (S b).I, if tag b k = d then (1 : ℂ) else 0
    let Match := fun f z => ResidualMatch B x D allowed s.val 1
      (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z
    (∀ f, ∃ z, Match f z) ∧ (∀ d, c d ≠ 0) ∧
    ∃ (p : J → ℂˣ) (T : ∀ d, Extension η (π d)),
      (∀ d, (p d : ℂ) = label d ∧ (T d).toLinearMap = 1) ∧
      (∀ f z, Match f z → ∑ d, c d * (p d : ℂ) *
        twistedDistribution μ (π d) (ha d) (T d).toLinearMap f = z) ∧
      ∀ d (ℓ : functionals N ψ (π d)), ℓ.val.comp ((p d : ℂ) • (T d).toLinearMap) = ℓ.val

end Langlands.Endoscopy.Tempered
