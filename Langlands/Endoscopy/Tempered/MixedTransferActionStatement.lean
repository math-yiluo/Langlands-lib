import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement
import Langlands.Endoscopy.Tempered.MixedOrbitalStatement
import Langlands.Endoscopy.Tempered.MixedGenericActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open scoped Classical TensorProduct
universe u v w i g r o a e b d q h j l k s t

namespace MixedLevi

set_option maxHeartbeats 3000000 in
/-- Cycle data for the GL comparison and the full point-group normalization
on tests matched in the cycle coordinates and the ordered residual coordinates. -/
def CycleComparison {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {x : Key K} {p : B.ProperInduction x} {L : B.GeneralLinear}
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w) (ε : (B.group p.residual).X)
    {s : A (B.P p.residual).I} (Y : D.OrderedCuts p.residual s)
    (Φ : Distribution (p.GLProduct L)) : Prop :=
  let y := p.residual
  ∃ (c : ℕ) (Z : Fin c → LocalGroup.{e}) (hz : ∀ i, SecondCountableTopology (Z i).X)
    (σ : ∀ i, (Z i).X →* (Z i).X) (_ : ∀ i, Continuous (σ i))
    (m : Fin c → ℕ) (R : Fin c → LocalGroup.{b}) (hr : ∀ i, SecondCountableTopology (R i).X)
    (Γ : Fin c → Type d),
    letI := hz
    letI := hr
    let X := fun i => Fin (m i + 1) → (Z i).X
    let ν := fun i => Measure.pi (fun _ : Fin (m i + 1) => (Z i).haar)
    ∃ (η : ∀ i, X i →* X i) (_ : ∀ i, Continuous (η i))
      (O : LeviOrbitFamily.{0,e,q,d} Γ ν η)
      (E : LeviOrbitFamily.{0,b,q,d} Γ (fun i => (R i).haar) (fun i => MonoidHom.id (R i).X))
      (Single : ∀ i, SchwartzBruhat (Z i).X → ℂ → Prop) (S : ∀ i, Distribution (R i).X),
      (∀ i, HasSingleTransfer O E i (Z i).haar (σ i) (m i) (ContinuousMulEquiv.refl _)
        (Single i) (S i)) ∧
      let Match := fun i => CycleMatch (Z i).haar (m i) (Single i)
      (∀ i f, ∃ z, Match i f z) ∧
      ∃ (H : LocalGroup.{g}) (α : p.GLProduct L ≃ₜ* (∀ i, X i))
        (β : H.X ≃ₜ* (∀ i, (R i).X)) (stable : Distribution H.X),
        (∀ (f : ∀ i, SchwartzBruhat (X i)) (z : Fin c → ℂ), (∀ i, Match i (f i) (z i)) →
          Φ (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) = ∏ i, z i) ∧
        (∀ h : ∀ i, SchwartzBruhat (R i).X,
          stable (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor h)) =
            ∏ i, S i (h i)) ∧
        ∀ φ k, LeviIndex.Supported D y s H k →
          (∀ γ δ, LeviIndex.ratio D y s * O.productSum γ (Hecke.TestFunction.pullback
            α.symm.toHomeomorph (Distribution.partialApplySnd (OrderedResidual.source Y δ) φ)) =
            E.productSum γ (Hecke.TestFunction.pullback β.symm.toHomeomorph
              (Distribution.partialApplySnd (OrderedResidual.target Y δ) k))) →
          pointTrace T ε φ = LeviIndex.pointTarget D y s H stable k

end MixedLevi

set_option maxHeartbeats 4900000 in
/-- Actual paired operators, connected restriction and the generic scalar obtained
from full Levi matching with single transfers in signed cycles. -/
def MixedTransferActionStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,max g r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    (∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) →
    let y := p.residual
    let Q := B.packet y
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      y.G.Tempered y.ψ → (B.P y).sArthur = 0 →
      (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
      (y.G ≠ Index.splitEven 0 → ResidualComponent B y s ε) →
      (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
      ∀ (Y₀ : D.OrderedCuts y s), OrderedResidual.Geometry Y₀ →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      CycleComparison.{u,v,w,i,g,r,o,a,e,b,d,q} T ε Y₀ Φ →
      MixedLevi.Compatible T s ε ∧ ResidualNatural B y s ε ∧
      (∀ f h, MixedLevi.trace T ε f h = Φ f * B.S.distribution (B.P y) Q s h) ∧
      (∀ j, let c := Q.toSupport j
        (T c).extension.toLinearMap = B.sign y j s • TensorProduct.map U.toLinearMap
          (((B.group y).model c.val).representation ε) ∧
        original T ε c = B.sign y j s • TensorProduct.map U.toLinearMap LinearMap.id) ∧
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ)
      (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    (y.G ≠ Index.splitEven 0 → SignedResidualGeneric B y D s ε N₀ ξ) →
    (∀ ℓ : functionals N ψ (p.glModel L), ℓ.val.comp U.toLinearMap = ℓ.val) →
    let μ := (blocks p L).haar.prod (B.group y).haar
    let H := (⊤ : Subgroup (p.GLProduct L)).prod (residualGroup B y)
    let hH : IsOpen (H : Set (p.Levi L)) := isOpen_univ.prod (B.group y).identity.isOpen
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (P : Parabolic G) (d : Lift P P) [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      (α : P.M ≃ₜ* H) (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ),
    ν.map α = μ.comap ((↑) : H → p.Levi L) →
    (∀ m, w.act (α m).val = (α (d.levi m)).val) →
    (∀ n : N, ∃ m : U₀, (α m.val).val = (n.val, 1) ∧ χ₀ m = ψ n) →
    (∀ n : N₀, ∃ m : U₀, (α m.val).val = (1, n.val) ∧ χ₀ m = ξ n) →
    let τ := fun b => p.inducing L (Q.toSupport b)
    let σ := fun b => ((τ b).comp H.subtype).comp α.toMonoidHom
    let A := fun b => (T (Q.toSupport b)).extension.toLinearMap
    ∀ (S : ∀ b, Splitting.{h,max g r,max g r,k} (σ b)) {J : Type j} [Fintype J] {V : J → Type l}
      [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (π : ∀ c, Representation ℂ P.M (V c)) (hπ : ∀ c, IsAdmissible (π c))
      (tag : ∀ b, (S b).I → J),
    (∀ c, ∃ b i, tag b i = c) → (∀ b i, Nonempty (((S b).rep i).Equiv (π (tag b i)))) →
    ∃ E : ∀ c, (d.act (π c)).Equiv (π c),
      (∀ c b (f : (π c).IntertwiningMap (σ b)) y, f (E c y) = A b (f y)) ∧
      (∀ b f, twistedDistribution μ (τ b) (p.inducing_admissible L (Q.toSupport b)) (A b)
        (cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) =
        ∑ i : (S b).I, twistedDistribution ν (π (tag b i)) (hπ (tag b i))
          (E (tag b i)).toLinearMap f) ∧
      (∀ c (ω : functionals U₀ χ₀ (π c)), ω.val.comp (E c).toLinearMap = ω.val) ∧
      ∀ (Y : Subgroup G) (χ : Y →* ℂˣ) (C : JacquetCell Y)
        (R₀ : ∀ c, (P.ind (π c)).IntertwiningMap (P.ind (d.act (π c))))
        (Δ : ∀ c, Splitting.{h, max h l, s, t} (P.ind (π c))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ c, Nontrivial (functionals Y χ (P.ind (π c))) →
          Module.finrank ℂ (functionals Y χ (P.ind (π c))) = 1 ∧
          Module.finrank ℂ (functionals Y χ (P.ind (d.act (π c)))) = 1 ∧
          IsSmooth ((d.act (π c)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π c)) (Ω : functionals Y χ (P.ind (π c)))
            (Ωd : functionals Y χ (P.ind (d.act (π c)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π c) ω.val Ω ∧
            JacquetValue C χ P (d.act (π c)) ω.val Ωd ∧
            d.WhittakerEquation (π c) (R₀ c) Ω Ωd) →
        let R := fun c => P.ind (π c)
        let Z := fun c => d.selfMap (π c) (R₀ c) (E c)
        FixesGeneric Z Δ Y χ ∧
        ∀ (μG : Measure G) [μG.IsHaarMeasure] (hR : ∀ c, IsAdmissible (R c)) (c₀ : J),
          Nontrivial (functionals Y χ (R c₀)) →
          (∀ c, c ≠ c₀ → ¬ Nontrivial (functionals Y χ (R c))) →
          ∃ z : Occ Δ → ℂ, Diagonal Z Δ z ∧
            (∀ f, operatorSum μG R hR Z f = ∑ b, z b * theta μG Δ b f) ∧
            (∃ b : Occ Δ, b.1 = c₀ ∧ Generic Δ Y χ b ∧
              (∀ b', Generic Δ Y χ b' → b' = b) ∧ z b = 1) ∧
            (∑ b, if Generic Δ Y χ b then z b else 0) = 1

end Langlands.Endoscopy.Tempered
