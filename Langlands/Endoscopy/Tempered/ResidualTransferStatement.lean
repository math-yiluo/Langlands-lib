import Langlands.Endoscopy.Tempered.CosetRestrictionStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.Endoscopy.Tempered.OuterPairingStatement
import Langlands.Endoscopy.Classification.StandardDescentProof
import Langlands.Endoscopy.ECR.ParabolicDescent

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- The open algebraic identity component of the residual group. -/
abbrev residualGroup := (B.group x).identity.toSubgroup

/-- The given full representation restricted to the identity component. -/
abbrev residualRep (b : (B.packet x).Occ) :=
  (packetRep B x b).comp (residualGroup B x).subtype

/-- Resolution of each restricted occurrence, including possible exchanged summands.
`none` means the corresponding diagonal block of the representative is zero.
For fixed summands the equivalence uses a common representative for each class.
The scalar `δ` records the change of extension relative to that representative. -/
structure ResidualRestriction (s : A (B.P x).I) (ε : (B.group x).X)
    {J : Type j} {V : J → Type r} [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
    (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
    (p : J → ℂˣ) {θ : residualGroup B x ≃* residualGroup B x}
    (T : ∀ d, Extension θ (ρ d)) where
  acts : ∀ h : residualGroup B x, (θ h : (B.group x).X) = ε * h * ε⁻¹
  adm : ∀ b, IsAdmissible (residualRep B x b)
  I : (B.packet x).Occ → Type t
  [fin : ∀ b, Fintype (I b)]
  Y : ∀ b, I b → Type r
  [add : ∀ b k, AddCommGroup (Y b k)]
  [mod : ∀ b k, Module ℂ (Y b k)]
  σ : ∀ b k, Representation ℂ (residualGroup B x) (Y b k)
  admissible : ∀ b k, IsAdmissible (σ b k)
  inc : ∀ b k, (σ b k).IntertwiningMap (residualRep B x b)
  proj : ∀ b k, Representation.IntertwiningMap (residualRep B x b) (σ b k)
  resolve : ∀ b, ∑ k, (inc b k).toLinearMap ∘ₗ (proj b k).toLinearMap = LinearMap.id
  tag : ∀ b, I b → Option J
  exchanged : ∀ b k, tag b k = none →
    (proj b k).toLinearMap ∘ₗ packetRep B x b ε ∘ₗ (inc b k).toLinearMap = 0
  fixed : ∀ b k d, tag b k = some d →
    ∃ (e : (σ b k).Equiv (ρ d)) (δ : ℂˣ),
      B.sign x b s * (δ : ℂ) = (p d : ℂ) ∧
      e.toLinearEquiv.conj
        ((proj b k).toLinearMap ∘ₗ packetRep B x b ε ∘ₗ (inc b k).toLinearMap) =
          (δ : ℂ) • (T d).toLinearMap

attribute [instance] ResidualRestriction.fin

/-- Linear combinations of tests on the residual coset. Each test matches
one tensor or a sum of an allowed size. The values carry both endoscopic indices. -/
def ResidualMatch (D : B.Transfers.{u,v,w,i,g,r,o,a}) (allowed : ℕ → Prop) (s : A (B.P x).I)
    (ε : (B.group x).X) (f : SchwartzBruhat (residualGroup B x)) (z : ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (φ : Fin n → B.S.Test (B.P x).group)
    (m : Fin n → ℕ) (h : ∀ k, Fin (m k) → (D.E x s).Tests),
    (∀ k, (m k = 1 ∨ allowed (m k)) ∧ B.S.Support (B.P x) s (φ k) ∧
      ECR.Parabolic.MatchesSum (D.E x s) (φ k) (h k)) ∧
    cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f = ∑ k, c k • φ k ∧
    (∑ k, c k * ∑ l, (D.E x s).value (h k l)) = z

end

/-- Lower-degree ECR2 yields the residual character identity on the connected
fixed classes, with their actual occurrence counts divided by the full index. -/
def ResidualTransferStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi) (allowed : ℕ → Prop),
    (∀ y : Key K, y.G = M.residual → y.G.Smaller G → y.G.Tempered y.ψ → D.ECR2 y) →
    (∀ y : Key K, y.G = M.residual → y.G.Smaller G → y.G.Tempered y.ψ →
      ∀ s n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) →
    ∀ (x : Key K), x.G = M.residual → x.G.Tempered x.ψ → (B.P x).sArthur = 0 →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X)
      [LocallyCompactSpace (residualGroup B x)] [MeasurableSpace (residualGroup B x)]
      [BorelSpace (residualGroup B x)] (ν : Measure (residualGroup B x)) [ν.IsHaarMeasure],
      ν = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) →
    ∀ {J : Type j} [Fintype J] [DecidableEq J] {V : J → Type r}
      [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d)) (ha : ∀ d, IsAdmissible (ρ d))
      (p : J → ℂˣ) {θ : residualGroup B x ≃* residualGroup B x}
      (T : ∀ d, Extension θ (ρ d)) (R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s ε ρ p T)
      (f : SchwartzBruhat (residualGroup B x)) (z : ℂ), ResidualMatch B x D allowed s ε f z →
      let c := fun d : J => (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
        ∑ b, ∑ k : R.I b, if R.tag b k = some d then (1 : ℂ) else 0
      ∑ d, c d * (p d : ℂ) * twistedDistribution ν (ρ d) (ha d) (T d).toLinearMap f = z

end Langlands.Endoscopy.Tempered
