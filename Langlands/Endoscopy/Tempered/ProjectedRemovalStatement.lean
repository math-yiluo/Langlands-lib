import Langlands.Endoscopy.Tempered.ProjectedWeakStatement
import Langlands.Endoscopy.Generic.OuterExpansion
import Langlands.Endoscopy.Tempered.ClassicalRemovalStatement
import Langlands.Endoscopy.Tempered.PacketReturnStatement

/-! # Scalar removal on projected and supported tests -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic

universe u v w i g r o a j t m y l e d b x s k
universe j' h' a' v' p' o' k' l' s' t'
universe b₁ e₁

open Generic.ClassicalPacket Filter

set_option maxHeartbeats 5000000 in
/-- Local application of the scalar calculation to the two relations carrying
one common scalar. The source copy number and transfer normalization remain
visible until the last implication. -/
def ProjectedRemovalStatement : Prop :=
  ∀ (Prow : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace Prow.H] [Prow.haar.IsHaarMeasure]
    [NonarchimedeanGroup Prow.H],
    let B := Prow.B
    let D := Prow.D
    let G₀ := Prow.x.G
  ∀ (M : G₀.ProperLevi) (allowed : ℕ → Prop),
    (∀ q : Key Prow.K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ → D.ECR2 q) →
    (∀ q : Key Prow.K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ →
      ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet q) (D.E q z) n) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      (P : Parabolic Prow.H) (w : Lift P P)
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
    ∀ {I : Type j} [Fintype I] (L : CharacterFamily.{g,j,x} P.M I),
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
    ∀ (U : Subgroup Prow.H) (χ : U →* ℂˣ) (C : JacquetCell U)
      (R : ∀ a, (P.ind (π a)).IntertwiningMap (P.ind (w.act (π a))))
      (Δ : ∀ a, Splitting.{g, max g x, s, k} (P.ind (π a))),
        IsClosed (P.P : Set Prow.H) → IsClosed (C.domain : Set Prow.H) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : Prow.H) * C.long⁻¹ * (q.2 : Prow.H)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        IsClosed (U : Set Prow.H) → IsOpen (χ.ker : Set U) →
        (∃ K : Set Prow.H, IsCompact K ∧ ∀ x : Prow.H, ∃ p : P.P, ∃ y ∈ K, (p : Prow.H) * y = x) →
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
      ∀ (hY : ∀ b, IsAdmissible (Y b)),
  ∀ {F₁ : Type} [Field F₁] [CharZero F₁] [ValuativeRel F₁]
    [TopologicalSpace F₁] [IsNonarchimedeanLocalField F₁]
    (X₁ : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,a',b₁,h',v',e₁}
      F₁ Prow.B.S Prow.pair.split.pos.param)
    (X₂ : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,a',b₁,h',v',e₁}
      F₁ Prow.B.S Prow.pair.split.neg.param)
    (A₂ : Generic.ClassicalPacket.ProductData X₁ X₂)
    (V₁ : Generic.TableChart Prow.B X₁ X₁.w₀) (V₂ : Generic.TableChart Prow.B X₂ X₂.w₀)
    (matchTest : SchwartzBruhat Prow.H → SchwartzBruhat (X₁.G × X₂.G) → Prop),
    let H' := X₁.G × X₂.G
    let dh := X₁.μ.prod X₂.μ
    let σ' := A₂.characters X₁ X₂
    let weight := fun _ : X₁.Q.I × X₂.Q.I => (1 : ℂ)
    let M' := Prow.projectedMatch V₁.c V₂.c matchTest
    ∀ {B' : Type p'} [Fintype B'] (U' : B' → Subgroup H') (χ' : ∀ r, U' r →* ℂˣ)
      (htest : RegularTest.{g,h',max j' k,a',s,v',o',p',k',l'} Prow.haar dh (occurrenceFamily Δ') σ'
        matchTest U χ U' χ')
      (t₁ : SchwartzBruhat htest.Y →ₗ[ℂ] SchwartzBruhat htest.Y)
      (t₂ t₃ : SchwartzBruhat htest.Z →ₗ[ℂ] SchwartzBruhat htest.Z),
        OuterCompatible htest.A Prow.c t₁ →
        OuterCompatible htest.B (productAut V₁.c (.refl _)) t₂ →
        OuterCompatible htest.B (productAut (.refl _) V₂.c) t₃ →
        ∀ {S : Type t'} [One S] (d : B' → (X₁.Q.I × X₂.Q.I) → S → ℂ),
          (∀ r b, d r b 1 = 1) →
          (∀ r, SmoothStrong (U' r) (χ' r) σ'.rep (d r)) →
        ∀ (n₁ : ℕ) (u₀ ε : ℂ),
          let op := operatorSum Prow.haar Y hY T
          let st := σ'.weighted dh weight
          let z := u₀ * (ε * TablePlace.scale Prow.sourceIndex n₁)
          let s₀ := Prow.p.component Prow.z + (Prow.B.P Prow.x).sArthur
          Proportional M' op st z →
          (∀ f, Prow.B.S.Support (Prow.B.P Prow.x) s₀ f → ∀ h,
            (Prow.D.E Prow.x s₀).Matches f h →
            (Prow.D.E Prow.x s₀).value h = ε * Prow.R.value Prow.p Prow.z f) →
          z = 1 ∧ (∀ f f', M' f f' → st f' = op f) ∧
          (∃ f : SchwartzBruhat Prow.H, f ≠ 0 ∧ op f = 1) ∧
          (u₀ = 1 → n₁ = Prow.sourceIndex →
            ε = 1 ∧ InducedLabels.Supported Prow.R Prow.p Prow.z)

end Langlands.Endoscopy.Tempered
