import Langlands.Endoscopy.Tempered.ResidualTransferStatement
import Langlands.Endoscopy.Generic.Strong

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- Component representatives for evaluation of the connected packet labels. -/
abbrev ConnectedElements :=
  {s : A (B.P x).I // B.C.kind (B.P x).group = .evenO → s ∈ (B.P x).family.plus}

/-- Group together all fixed summands with a given tag. -/
def residualWeight {s : A (B.P x).I} {ε : (B.group x).X}
    {J : Type j} [DecidableEq J] {V : J → Type r}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
    {ρ : ∀ d, Representation ℂ (residualGroup B x) (V d)}
    {p : J → ℂˣ} {θ : residualGroup B x ≃* residualGroup B x}
    {T : ∀ d, Extension θ (ρ d)}
    (R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s ε ρ p T) (d : J) : ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ b, ∑ k : R.I b, if R.tag b k = some d then (1 : ℂ) else 0

end

/-- The connected character sum and normalization for the residual factor.
For a connected representative use strong genericity. For the outer action
use detection of the two full extensions on the involution coset. -/
def ResidualNormalizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi) (allowed : ℕ → Prop),
    (∀ y : Key K, y.G = M.residual → y.G.Smaller G → y.G.Tempered y.ψ → D.ECR2 y) →
    (∀ y : Key K, y.G = M.residual → y.G.Smaller G → y.G.Tempered y.ψ →
      ∀ s n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) →
    ∀ (x : Key K), x.G = M.residual → 0 < x.G.degree → x.G.Tempered x.ψ →
    (B.P x).sArthur = 0 →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X)
      [LocallyCompactSpace (residualGroup B x)] [MeasurableSpace (residualGroup B x)]
      [BorelSpace (residualGroup B x)] (ν : Measure (residualGroup B x)) [ν.IsHaarMeasure],
      ν = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) →
    ∀ {J : Type j} [Fintype J] [DecidableEq J] {V : J → Type r}
      [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d)) (ha : ∀ d, IsAdmissible (ρ d))
      (p : J → ℂˣ) {θ : residualGroup B x ≃* residualGroup B x}
      (T : ∀ d, Extension θ (ρ d)) (R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s ε ρ p T)
      (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ),
      (∀ d, ∃ b k, R.tag b k = some d ∧ ∀ y, R.proj b k (R.inc b k y) = y) →
      ((ε = 1 ∧ ∃ (s₀ : ConnectedElements B x) (label : J → ConnectedElements B x → ℂ),
          s₀.val = s ∧ Generic.SmoothStrong U χ ρ label ∧
          ∀ b k d, R.tag b k = some d → label d s₀ = B.sign x b s) ∨
       (B.C.kind (B.P x).group = .evenO ∧ B.Paired x ∧ s ∉ (B.P x).family.plus ∧
        ε ∉ (B.group x).identity ∧ ε ^ 2 = 1 ∧
        ∃ (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) (h : N →* U),
          (∀ n, ((h n : residualGroup B x) : (B.group x).X) = n) ∧
          (∀ n, χ (h n) = ψ n) ∧ DetectsOuterGeneric B x D s ε N ψ ∧
          ∃ a b : (B.packet x).Occ, a ≠ b ∧ ∀ j,
            Nontrivial (functionals N ψ (packetRep B x j)) ↔ j = a ∨ j = b)) →
      (residualGroup B x).index = (B.C.kind (B.P x).group).index ∧
      (∀ f z, ResidualMatch B x D allowed s ε f z →
        ∑ d, residualWeight B x R d * (p d : ℂ) *
          twistedDistribution ν (ρ d) (ha d) (T d).toLinearMap f = z) ∧
      ∀ d, residualWeight B x R d ≠ 0 ∧
        ∀ ℓ : functionals U χ (ρ d), ℓ.val.comp ((p d : ℂ) • (T d).toLinearMap) = ℓ.val

end Langlands.Endoscopy.Tempered
