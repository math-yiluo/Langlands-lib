import Langlands.Endoscopy.Tempered.ResidualNormalizationStatement
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.TwistedCharacter.Exactness

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t m y

/-- The residual factor in the coordinates of the Levi. In degree zero take
one copy of the trivial character of the trivial connected group. Otherwise
transport from a resolution of the restricted full packet. -/
def IsResidualSlot {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {G : Index (Quadratic W)} (M : G.ProperLevi) (allowed : ℕ → Prop)
    {H : Type m} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (μ : Measure H) (η : H ≃* H) (N : Subgroup H) (ψ : N →* ℂˣ)
    {J : Type j} [Fintype J] [DecidableEq J] {X : J → Type y}
    [∀ d, AddCommGroup (X d)] [∀ d, Module ℂ (X d)]
    (π : ∀ d, Representation ℂ H (X d)) (c : J → ℂ)
    (Match : SchwartzBruhat H → ℂ → Prop) : Prop :=
  (M.residual.degree = 0 ∧ Subsingleton H ∧ Nonempty J ∧ Subsingleton J ∧
    (∀ d, Module.finrank ℂ (X d) = 1 ∧ c d = 1) ∧
    ∀ f z, Match f z ↔ z = ∫ h, f h ∂μ) ∨
  ∃ (x : Key K) (s : A (B.P x).I) (ε : (B.group x).X)
    (_ : LocallyCompactSpace (residualGroup B x)) (_ : MeasurableSpace (residualGroup B x))
    (_ : BorelSpace (residualGroup B x)) (ν : Measure (residualGroup B x)) (_ : ν.IsHaarMeasure)
    (β : H ≃ₜ* residualGroup B x) (V : J → Type r)
    (_ : ∀ d, AddCommGroup (V d)) (_ : ∀ d, Module ℂ (V d))
    (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
    (p : J → ℂˣ) (θ : residualGroup B x ≃* residualGroup B x)
    (T : ∀ d, Extension θ (ρ d)) (R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s ε ρ p T)
    (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ) (axis : U →* N),
    x.G = M.residual ∧ 0 < x.G.degree ∧ x.G.Tempered x.ψ ∧ (B.P x).sArthur = 0 ∧
    ν = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) ∧
    μ.map β = ν ∧ (∀ h, β (η h) = θ (β h)) ∧
    (∀ u, β (axis u) = (u : residualGroup B x)) ∧ (∀ u, ψ (axis u) = χ u) ∧
    (∀ d, IsAdmissible (ρ d) ∧ Nonempty ((π d).Equiv ((ρ d).comp β.toMonoidHom))) ∧
    (∀ d, c d = residualWeight B x R d) ∧
    (∀ f, ∃ z, ResidualMatch B x D allowed s ε f z) ∧
    (∀ f z, Match f z ↔ ResidualMatch B x D allowed s ε
      (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z) ∧
    (∀ d, ∃ b k, R.tag b k = some d ∧ ∀ y, R.proj b k (R.inc b k y) = y) ∧
    ((ε = 1 ∧ ∃ (s₀ : ConnectedElements B x) (label : J → ConnectedElements B x → ℂ),
        s₀.val = s ∧ Generic.SmoothStrong U χ ρ label ∧
        ∀ b k d, R.tag b k = some d → label d s₀ = B.sign x b s) ∨
     (B.C.kind (B.P x).group = .evenO ∧ B.Paired x ∧ s ∉ (B.P x).family.plus ∧
      ε ∉ (B.group x).identity ∧ ε ^ 2 = 1 ∧
      ∃ (L : Subgroup (B.group x).X) (ξ : L →* ℂˣ) (h : L →* U),
        (∀ n, ((h n : residualGroup B x) : (B.group x).X) = n) ∧
        (∀ n, χ (h n) = ξ n) ∧ DetectsOuterGeneric B x D s ε L ξ ∧
        ∃ a b : (B.packet x).Occ, a ≠ b ∧ ∀ j,
          Nontrivial (functionals L ξ (packetRep B x j)) ↔ j = a ∨ j = b))

/-- The residual comparison, transported to a factor of the Levi product. -/
def ResidualSlotStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi) (allowed : ℕ → Prop),
    (∀ x : Key K, x.G = M.residual → x.G.Smaller G → x.G.Tempered x.ψ → D.ECR2 x) →
    (∀ x : Key K, x.G = M.residual → x.G.Smaller G → x.G.Tempered x.ψ →
      ∀ s n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet x) (D.E x s) n) →
    ∀ {H : Type m} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
      [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
      (η : H ≃* H) (N : Subgroup H) (ψ : N →* ℂˣ)
      {J : Type j} [Fintype J] [DecidableEq J] {X : J → Type y}
      [∀ d, AddCommGroup (X d)] [∀ d, Module ℂ (X d)]
      (π : ∀ d, Representation ℂ H (X d)) (ha : ∀ d, IsAdmissible (π d))
      (c : J → ℂ) (Match : SchwartzBruhat H → ℂ → Prop),
      IsResidualSlot.{u,v,w,i,g,r,o,a,j,t,m,y} B D M allowed μ η N ψ π c Match →
      (∀ f, ∃ z, Match f z) ∧ (∀ d, c d ≠ 0) ∧
      ∃ (p : J → ℂˣ) (T : ∀ d, Extension η (π d)),
        (∀ f z, Match f z → ∑ d, c d * (p d : ℂ) *
          twistedDistribution μ (π d) (ha d) (T d).toLinearMap f = z) ∧
        ∀ d (ℓ : functionals N ψ (π d)), ℓ.val.comp ((p d : ℂ) • (T d).toLinearMap) = ℓ.val

end Langlands.Endoscopy.Tempered
