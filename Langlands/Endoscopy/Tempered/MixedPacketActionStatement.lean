import Langlands.Endoscopy.Tempered.MixedTransferActionStatement
import Langlands.Endoscopy.Tempered.SignedResidualPacketStatement
import Langlands.Endoscopy.Outer.PacketDetectionStatement
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.CoTempered.OrderedSwap

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open scoped Classical TensorProduct
universe u v w i g r o a e b d q h j l k s t j₀ t₀ q₀

namespace MixedLevi
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,max g r,o} K) (y : Key K)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) (s : A (B.P y).I)
    (ε : (B.group y).X) (N : Subgroup (B.group y).X) (ξ : N →* ℂˣ)

/-- Three character evaluations for a single matching tensor on the outside
component. The values on the full group are traces on Whittaker spaces. -/
def OuterTests : Prop :=
  let E := D.E y s
  ∃ (h : Outer.Preserves ε N ξ) (f : B.S.Test (B.P y).group) (z : E.Tests),
    B.C.kind E.split.pos.param.group = .symplectic ∧
    B.C.kind E.split.neg.param.group = .symplectic ∧
    E.split.pos.param.sArthur = 0 ∧ E.split.neg.param.sArthur = 0 ∧
    B.S.Support (B.P y) s f ∧ E.Matches f z ∧
    (∀ j, B.S.theta (B.P y).group ((B.packet y).label j) f =
      Outer.whittakerTrace h (packetRep B y j)) ∧
    Outer.Single (fun j => B.S.theta E.split.pos.param.group (E.posPacket.label j) z.1.val) ∧
    Outer.Single (fun j => B.S.theta E.split.neg.param.group (E.negPacket.label j) z.2.val)

/-- The connected residual packet, with the outside test required only for
an outside representative of a nonzero even orthogonal group. -/
def ResidualData : Prop :=
  (y.G = Index.splitEven 0 → Nonempty (B.packet y).Occ) ∧
  (y.G ≠ Index.splitEven 0 → ∃ hn : N ≤ residualGroup B y,
    ResidualSelection.{u,v,w,i,g,max g r,o,j₀,t₀,q₀} B y N ξ hn ∧
    (B.C.kind (B.P y).group = .evenO → B.EvenAction y ∧
      (∀ (V : Type (max g r)) [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (residualGroup B y) V), IsAdmissible ρ → ρ.IsIrreducible →
          Outer.AtMostOne (N.subgroupOf (residualGroup B y))
            (ξ.comp (Subgroup.subgroupOfEquivOfLe hn).toMonoidHom) ρ) ∧
      (s ∉ (B.P y).family.plus → Function.Injective (B.packet y).pairing ∧
        OuterTests B y D s ε N ξ)))

end MixedLevi

set_option maxHeartbeats 5500000 in
/-- Mixed inducing classes with residual labels read on connected constituents.
The parity condition on the representative is specific to even orthogonal groups. -/
def MixedPacketActionStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,max g r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : B.ProperInduction x),
    B.Presents x → x.G.Tempered x.ψ → B.Presents p.residual →
    let y := p.residual
    let Q := B.packet y
    (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      B.Paired z ∧ (B.packet z).MultiplicityFree ∧ D.ECR2 z) →
    ∀ (I : OrderedSwap.Reflections B) (s : A (B.P y).I),
    let ε := OrderedSwap.shift I y s
    ∀ (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    ResidualData.{u,v,w,i,g,r,o,a,j₀,t₀,q₀} B y D s ε N₀ ξ →
    y.G.Smaller x.G ∧ y.G.Tempered y.ψ ∧ (B.P y).sArthur = 0 ∧
    (∀ j, B.C.dim (p.gl j) < x.G.degree ∧ B.C.arthurDim (p.gl j) = 1) ∧
    Nonempty Q.Occ ∧
    (∀ j (ℓ : functionals N₀ ξ (packetRep B y j)),
      ℓ.val.comp (B.sign y j s • packetRep B y j ε) = ℓ.val) ∧
    (OrderedSwap.Outer B y →
      (∀ j, FiniteDimensional ℂ (functionals N₀ ξ (packetRep B y j))) ∧
      (∑ j : Q.Occ, Module.finrank ℂ (functionals N₀ ξ (packetRep B y j))) = 2 ∧
      (s ∉ (B.P y).family.plus → DetectsOuterGeneric B y D s ε N₀ ξ ∧
        ∃ a b : Q.Occ, a ≠ b ∧ ∀ j, Nontrivial (functionals N₀ ξ (packetRep B y j)) ↔
          j = a ∨ j = b)) ∧
    ∀ (L : B.GeneralLinear) [∀ j, SecondCountableTopology (L.points (p.gl j))]
      [SecondCountableTopology (B.group y).X]
      (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
      (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
      (θ : p.GLProduct L ≃ₜ* p.GLProduct L),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    (∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) →
    ∀ (U : Extension θ.toMulEquiv (p.glModel L))
      (Y₀ : D.OrderedCuts y s), OrderedResidual.Geometry Y₀ →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      CycleComparison.{u,v,w,i,g,r,o,a,e,b,d,q} T ε Y₀ Φ →
      MixedLevi.Compatible T s ε ∧ ResidualNatural B y s ε ∧
      (∀ f h, MixedLevi.trace T ε f h = Φ f * B.S.distribution (B.P y) Q s h) ∧
      (∀ j, let c := Q.toSupport j
        (T c).extension.toLinearMap = B.sign y j s • TensorProduct.map U.toLinearMap
          (((B.group y).model c.val).representation ε) ∧
        original T ε c = B.sign y j s • TensorProduct.map U.toLinearMap LinearMap.id) ∧
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ),
    (∀ ℓ : functionals N ψ (p.glModel L), ℓ.val.comp U.toLinearMap = ℓ.val) →
    (∀ (j : Q.Occ) (M : Subgroup (p.Levi L)) (χ : M →* ℂˣ),
      (∀ n : N, ∃ m : M, m.val = (n.val, 1) ∧ χ m = ψ n) →
      (∀ n : N₀, ∃ m : M, m.val = (1, n.val) ∧ χ m = ξ n) →
      let c := Q.toSupport j
      ∀ Ω : functionals M χ (p.inducing L c),
        Ω.val.comp (T c).extension.toLinearMap = Ω.val ∧
        Ω.val.comp (TensorProduct.map U.toLinearMap
          (((B.group p.residual).model c.val).representation ε)) = B.sign y j s • Ω.val) ∧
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

#check Langlands.Endoscopy.Tempered.MixedLevi.OuterTests
#check Langlands.Endoscopy.Tempered.MixedLevi.ResidualData
#check Langlands.Endoscopy.Tempered.MixedPacketActionStatement
