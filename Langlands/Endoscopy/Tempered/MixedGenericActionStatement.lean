import Langlands.Endoscopy.Tempered.MixedLeviActionStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentStatement
import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker

open Packet MixedLevi
open scoped Classical TensorProduct
universe u v w i g r o a h j l k s t

set_option maxHeartbeats 3600000 in
/-- Connected restriction and the generic coefficient for a proper induction.
The GL product is treated as a single representation with its normalized action. -/
def MixedGenericActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    let y := p.residual
    let Q := B.packet y
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      y.G.Tempered y.ψ → (B.P y).sArthur = 0 →
      (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
      MixedLevi.Compatible T s ε → ResidualComponent B y s ε →
      (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      (∃ f, Φ f ≠ 0 ∧ ∀ h, B.S.Support (B.P y) s h →
        ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
          (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
          MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j)) →
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ)
      (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    SignedResidualGeneric B y D s ε N₀ ξ →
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
