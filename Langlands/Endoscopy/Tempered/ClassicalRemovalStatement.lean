import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic

universe u v w i g r o a j t m y l e d h b x s k
universe j' h' a' v' p' o' k' l' s' t'

/-- The family with a chosen representative at each connected index. -/
def CharacterFamily.select {M : Type h} [Group M] [TopologicalSpace M]
    {I : Type j} {I' : Type j'} (L : CharacterFamily.{h,j,x} M I) (pick : I' → I) :
    CharacterFamily.{h,j',x} M I' where
  V b := L.V (pick b)
  rep b := L.rep (pick b)
  adm b := L.adm (pick b)
  irr b := L.irr (pick b)

/-- The paired operators of the Levi identity in the connected scalar comparison.
The proportionality is on the selected connected family. -/
def ClassicalRemovalStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G₀ : Index (Quadratic W)) (M : G₀.ProperLevi) (allowed : ℕ → Prop),
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ → D.ECR2 q) →
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ →
      ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet q) (D.E q z) n) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      [TotallyDisconnectedSpace G] (dg : Measure G) [dg.IsHaarMeasure]
      (P : Parabolic G) (w : Lift P P)
      [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι) (n len : ι → ℕ) (sign : ι → ZMod 2)
      (pos : (Σ i : {i // i ≠ r}, Fin (len i.val + 1)) ≃ Fin M.blocks.length),
      (∀ i k, M.blocks.get (pos ⟨i,k⟩) = n i.val) →
    ∀ {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
      [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
      [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
      [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
      (α : P.M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
      ν.map α = Measure.pi μ →
      (∀ h i, α (w.levi h) i = θ i (α h i)) →
      (∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w.levi)^[z] h = h) →
    ∀ {I : Type j} [Fintype I] (L : CharacterFamily.{h,j,x} P.M I),
    let Wₘ := w.levi.toMulEquiv
    let J := FixedClass L Wₘ
    let π := fun a : J => L.rep a.val
    let hπ := fun a : J => L.adm a.val
    ∀ (A : ∀ a, (w.act (π a)).Equiv (π a))
      {V : J → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i))
      (_e : ∀ a, (π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)),
      (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
      (Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
        (FiniteTensor.external (ρ d)))) →
    ∀ (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ) (N : ∀ i, Subgroup (H i))
      (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U₀),
      (∀ i h, α (axis i h) = Pi.mulSingle i (h : H i)) →
      (∀ i h, χ₀ (axis i h) = ψ i h) →
    ∀ (c : J → ℂ) (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      IsResidualSlot.{u,v,w,i,g,r,o,a,j,t,m,y} B D M allowed (μ r) (θ r) (N r) (ψ r)
        (fun a => ρ a r) c (Match r) →
      (∀ i, i ≠ r → ∀ a, IsGLCycle.{l,e,m,d,y} σ hσ (n i) (len i) (sign i) (μ i)
        (θ i) (N i) (ψ i) (ρ a i) (Match i)) →
      (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
        ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A a).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
            ∏ i, z i) →
    ∀ (U : Subgroup G) (χ : U →* ℂˣ) (C : JacquetCell U)
      (R : ∀ a, (P.ind (π a)).IntertwiningMap (P.ind (w.act (π a))))
      (Δ : ∀ a, Splitting.{h, max h x, s, k} (P.ind (π a))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        IsClosed (U : Set G) → IsOpen (χ.ker : Set U) →
        (∃ K : Set G, IsCompact K ∧ ∀ x : G, ∃ p : P.P, ∃ y ∈ K, (p : G) * y = x) →
        Jacquet.Localization.IsLimitOfCompactSubgroups U →
        HeredityGeometry P.P U P.split.projection P.half χ U₀ χ₀ →
        (∀ b, IsSmooth ((L.rep b).comp P.split.projection)) →
        (∀ b, Nontrivial (functionals U₀ χ₀ (L.rep b)) →
          Module.finrank ℂ (functionals U₀ χ₀ (L.rep b)) = 1) →
        (∀ a, Nontrivial (functionals U₀ χ₀ (π a)) →
          ∃ (ω : functionals U₀ χ₀ (π a)) (Ω : functionals U χ (P.ind (π a)))
            (Ωw : functionals U χ (P.ind (w.act (π a)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π a) ω.val Ω ∧
            JacquetValue C χ P (w.act (π a)) ω.val Ωw ∧
            w.WhittakerEquation (π a) (R a) Ω Ωw) →
    ∀ {I' : Type j'} [Fintype I'] (pick : I' → I) {Sₘ : Type s'} (dₘ : I' → Sₘ → ℂ),
      SmoothStrong U₀ χ₀ (L.select pick).rep dₘ →
      (∀ b, Nontrivial (functionals U₀ χ₀ ((L.select pick).rep b)) →
        Nonempty ((w.act ((L.select pick).rep b)).Equiv ((L.select pick).rep b))) →
      let ix : FixedClass (L.select pick) Wₘ → J := fun b => ⟨pick b.val, b.property⟩
      let Y := fixedInduction P.P P.split.projection P.half (L.select pick) Wₘ
      let T := fun b => w.selfMap (π (ix b)) (R (ix b)) (A (ix b))
      let Δ' := fun b => Δ (ix b)
      ∀ (hY : ∀ b, IsAdmissible (Y b))
        {H' : Type h'} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
        [T2Space H'] [LocallyCompactSpace H'] [TotallyDisconnectedSpace H']
        [MeasurableSpace H'] [BorelSpace H'] (dh : Measure H') [dh.IsHaarMeasure]
        {Z : Type a'} [Fintype Z] (σ' : CharacterFamily.{h',a',v'} H' Z)
        (matchTest : SchwartzBruhat G → SchwartzBruhat H' → Prop)
        {B' : Type p'} [Fintype B'] (U' : B' → Subgroup H') (χ' : ∀ r, U' r →* ℂˣ),
        RegularTest.{h,h',max j' k,a',s,v',o',p',k',l'} dg dh (occurrenceFamily Δ') σ'
          matchTest U χ U' χ' →
        ∀ {S : Type t'} [One S] (d : B' → Z → S → ℂ) (weight : Z → ℂ),
          (∀ r b, d r b 1 = weight b) →
          (∀ r, SmoothStrong (U' r) (χ' r) σ'.rep (d r)) →
          ∀ z : ℂ, Proportional matchTest (operatorSum dg Y hY T) (σ'.weighted dh weight) z →
          z = 1 ∧
          (∀ f f', matchTest f f' → σ'.weighted dh weight f' = operatorSum dg Y hY T f) ∧
          ∃ f : SchwartzBruhat G, f ≠ 0 ∧ operatorSum dg Y hY T f = 1

end Langlands.Endoscopy.Tempered
