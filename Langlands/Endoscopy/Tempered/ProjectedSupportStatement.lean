import Langlands.Endoscopy.Tempered.ProjectedWeakWithCompanionsStatement
import Langlands.Endoscopy.Tempered.ProjectedRemovalStatement

/-! # Connected projections of a tempered packet row -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace

universe u v w i g r o a j t m y l e d b x s k
universe j' h' a' v' p' o' k' l' s' t'
universe jj yy ut ul uq xx uc uG uV uf uh us ub uW uY uk uR ud um un uI uS uL uJ uU uK uB uO uα uβ uγ uδ uε uη b₁ e₁
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

open Generic.ClassicalPacket Filter

set_option maxHeartbeats 5000000 in
/-- The local comparison data and a simultaneous globalization for one row,
with the source copies counted by the source index and transfer normalized by one. -/
inductive ProjectedData (Prow : TablePlace.{u,v,w,i,g,r,o,a}) : Prop where
  | mk :
    ∀ [LocallyCompactSpace Prow.H] [Prow.haar.IsHaarMeasure]
      [NonarchimedeanGroup Prow.H],
    ∀ (M : Prow.x.G.ProperLevi) (allowed : ℕ → Prop),
      (∀ q : Key Prow.K, q.G = M.residual → q.G.Smaller Prow.x.G → q.G.Tempered q.ψ → Prow.D.ECR2 q) →
      (∀ q : Key Prow.K, q.G = M.residual → q.G.Smaller Prow.x.G → q.G.Tempered q.ψ →
        ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (Prow.B.packet q) (Prow.D.E q z) n) →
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
      ∀ (A : ∀ a : FixedClass L w.levi.toMulEquiv, (w.act (L.rep a.val)).Equiv (L.rep a.val))
        {V : FixedClass L w.levi.toMulEquiv → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
        (ρ : ∀ a i, Representation ℂ (H i) (V a i))
        (_e : ∀ a, (L.rep a.val).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)),
        (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
        (Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
          (FiniteTensor.external (ρ d)))) →
      ∀ (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ) (N : ∀ i, Subgroup (H i))
        (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U₀),
        (∀ i h, α (axis i h) = Pi.mulSingle i (h : H i)) →
        (∀ i h, χ₀ (axis i h) = ψ i h) →
      ∀ (c : FixedClass L w.levi.toMulEquiv → ℂ) (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
        IsResidualSlot.{u,v,w,i,g,r,o,a,j,t,m,y} Prow.B Prow.D M allowed (μ r) (θ r) (N r) (ψ r)
          (fun a => ρ a r) c (Match r) →
        (∀ i, i ≠ r → ∀ a, IsGLCycle.{l,e,m,d,y} σ hσ (n i) (len i) (sign i) (μ i)
          (θ i) (N i) (ψ i) (ρ a i) (Match i)) →
        (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
          ∑ a, c a * twistedDistribution ν (L.rep a.val) (L.adm a.val) (A a).toLinearMap
            (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
              ∏ i, z i) →
      ∀ (U : Subgroup Prow.H) (χ : U →* ℂˣ) (C : JacquetCell U)
        (R : ∀ a : FixedClass L w.levi.toMulEquiv, (P.ind (L.rep a.val)).IntertwiningMap (P.ind (w.act (L.rep a.val))))
        (Δ : ∀ a : FixedClass L w.levi.toMulEquiv, Splitting.{g, max g x, s, k} (P.ind (L.rep a.val))),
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
          (∀ a : FixedClass L w.levi.toMulEquiv, Nontrivial (functionals U₀ χ₀ (L.rep a.val)) →
            ∃ (ω : functionals U₀ χ₀ (L.rep a.val)) (Ω : functionals U χ (P.ind (L.rep a.val)))
              (Ωw : functionals U χ (P.ind (w.act (L.rep a.val)))),
              ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (L.rep a.val) ω.val Ω ∧
              JacquetValue C χ P (w.act (L.rep a.val)) ω.val Ωw ∧
              w.WhittakerEquation (L.rep a.val) (R a) Ω Ωw) →
      ∀ {I' : Type j'} [Fintype I'] (pick : I' → I) {Sₘ : Type s'} (dₘ : I' → Sₘ → ℂ),
        SmoothStrong U₀ χ₀ (L.select pick).rep dₘ →
        (∀ b, Nontrivial (functionals U₀ χ₀ ((L.select pick).rep b)) →
          Nonempty ((w.act ((L.select pick).rep b)).Equiv ((L.select pick).rep b))) →
        ∀ (_hY : ∀ b, IsAdmissible (fixedInduction P.P P.split.projection P.half (L.select pick) w.levi.toMulEquiv b)),
    ∀ {F₁ : Type} [Field F₁] [CharZero F₁] [ValuativeRel F₁]
      [TopologicalSpace F₁] [IsNonarchimedeanLocalField F₁]
      (X₁ : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,a',b₁,h',v',e₁}
        F₁ Prow.B.S Prow.pair.split.pos.param)
      (X₂ : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,a',b₁,h',v',e₁}
        F₁ Prow.B.S Prow.pair.split.neg.param),
      X₁.full X₁.w₀ = Prow.pair.posPacket → X₂.full X₂.w₀ = Prow.pair.negPacket →
    ∀ (A₂ : Generic.ClassicalPacket.ProductData X₁ X₂)
      (V₁ : Generic.TableChart Prow.B X₁ X₁.w₀) (V₂ : Generic.TableChart Prow.B X₂ X₂.w₀)
      (matchTest : SchwartzBruhat Prow.H → SchwartzBruhat (X₁.G × X₂.G) → Prop),
      ∀ {B' : Type p'} [Fintype B'] (U' : B' → Subgroup (X₁.G × X₂.G)) (χ' : ∀ r, U' r →* ℂˣ)
        (htest : RegularTest.{g,h',max j' k,a',s,v',o',p',k',l'} Prow.haar (X₁.μ.prod X₂.μ)
          (occurrenceFamily (fun b : FixedClass (L.select pick) w.levi.toMulEquiv =>
            Δ ⟨pick b.val, b.property⟩)) (A₂.characters X₁ X₂)
          matchTest U χ U' χ')
        (t₁ : SchwartzBruhat htest.Y →ₗ[ℂ] SchwartzBruhat htest.Y)
        (t₂ t₃ : SchwartzBruhat htest.Z →ₗ[ℂ] SchwartzBruhat htest.Z),
          OuterCompatible htest.A Prow.c t₁ →
          OuterCompatible htest.B (productAut V₁.c (.refl _)) t₂ →
          OuterCompatible htest.B (productAut (.refl _) V₂.c) t₃ →
          ∀ {S : Type t'} [One S] (d : B' → (X₁.Q.I × X₂.Q.I) → S → ℂ),
            (∀ r b, d r b 1 = 1) →
            (∀ r, SmoothStrong (U' r) (χ' r) (A₂.characters X₁ X₂).rep (d r)) →
    Prow.B.Presents Prow.x →
      (Prow.R.lift Prow.p Prow.z.toWeyl).rep ∈ Prow.H → Function.Involutive Prow.c →
    ∀ {ιg : Type uI} [Fintype ιg] (L₀ : LocalData ιg Prow.x.G.Weil) (R₀ : Prow.StandardRow L₀)
      (P₀ : Setting.{uK,uB}) [CompactSpace (Global.AdeleQuotient P₀.E)]
      (A₀ : L₀.Simple P₀.C) (Hf : WeakGlobalization.Places.{uI,uK,uB,u,uO} P₀ A₀) (T₀ : Infinity P₀ A₀),
      P₀.seed = A₀.param → T₀.spectrum.ImageRules →
      (∀ p, P₀.InFamily p → Finite (Subgroup.center (P₀.centralizer p)) →
        Nonempty (T₀.spectrum.Coordinates p)) →
    ∀ (Ag : L₀.signs.Presentation.{uI,xx}) (Mg : L₀.signs.residual.Presentation.{uI,uS})
      (Q : L₀.signs.Presentation.{uI,uU})
      (cse : Regime) [Fintype (Signs.X Ag cse)],
      L₀.signs.Pattern cse → (L₀.signs.special = true → Prow.p.component Prow.z ∈ (Prow.B.P Prow.x).family.plus) →
      (cse = .regular → Prow.Reflects) →
    ∀ {Ng : Lifts.{xx,uc} (Signs.X Ag cse)} {Fg : Type uf}
      (Dgl : Family.{xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un} Ng Fg)
      (Cg : Signs.Coordinates Ag Q cse Dgl.distinguished.loc), Dgl.Inputs →
      (A₀.Assembled → Hf.FiniteTests → Spectrum.Tests (P := P₀) →
        (Signs.ArthurCase.{uI,xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
          Ag cse Dgl ∨
         Signs.MokCase.{uI,xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un,uSg,uHg,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
          Ag cse Dgl) ∨
        (Signs.ArthurCompanion.{uI,xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
          Ag cse Dgl ∨
         Signs.MokCompanion.{uI,xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un,uSg,uHg,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
          Ag cse Dgl)) →
    ∀ (Treal : T₀.Packets.{uI,uK,uB,u,uS,uL,uJ} Mg) (τ : Dgl.A ≃ InfinitePlace P₀.K)
      (Rreal : ∀ v, RealInduction.{uI,uS,uL,uJ,uα,uβ,uγ,uδ,uε,uη} (Treal.packet (τ v)))
      (ψg : ∀ v, (Rreal v).D.allowed → Dgl.archTest v),
    Prow.SourceSelection.{u,v,w,i,g,r,o,a,jj,yy,ut,ul,uq,j',max g x}
      (fixedInduction P.P P.split.projection P.half (L.select pick) w.levi.toMulEquiv)
      (fun b => w.selfMap (L.rep (pick b.val)) (R ⟨pick b.val, b.property⟩)
        (A ⟨pick b.val, b.property⟩)) Prow.sourceIndex →
      (∀ J₀ : L₀.signs.Classes (Prow.B.P Prow.x).family,
        (∀ j, R₀.block (J₀.tag ((Prow.B.P Prow.x).family.classOf j)) = (Prow.B.P Prow.x).block j) →
        ∀ i : Signs.X Ag cse,
          let loc := Dgl.distinguished.loc
          Signs.AtPacket Q J₀ (Cg.read (loc.fromN (loc.normalizer (Ng.u i)))) (Prow.p.component Prow.z) →
          Signs.AtPacket Q J₀ (Cg.read (loc.fromS (loc.semisimple (Ng.s i)))) (Prow.p.component Prow.z) →
          (∃ φ, Prow.SourceAt Dgl.distinguished i φ ∧
            Prow.ProjectedAt (Dgl.distinguished.target i) φ (TablePlace.factorChart Prow.positiveGroup
              Prow.negativeGroup V₁.β V₂.β) V₁.c V₂.c matchTest 1) ∧
          (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
            Q'.LocalDetection.{u,v,w,i,g,r,o,a,jj,yy,ut,ul,uq} ∧ (∃ φ, Q'.SourceAt (Dgl.aux v) i φ)) ∧
          ∀ (j₀ : Mg.S →ₗ[Bit] Ag.S), Signs.FromLevi Ag Mg j₀ → Function.Injective j₀ →
            ∀ e : Signs.X Ag cse ≃ Mg.S, e i = 0 → (∀ y, j₀ (e y) = y.val - i.val) →
              ∀ v, Nonempty ((Rreal v).Localizes e.toEmbedding (Dgl.arch v) (ψg v))) →
      ProjectedData Prow

/-- A simultaneous comparison at a connected lift gives the equality on the
original supported packet tests. -/
def ProjectedSupportStatement : Prop :=
  ∀ (Prow : TablePlace.{u,v,w,i,g,r,o,a}),
    ProjectedData.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,b,x,s,k,j',h',a',v',p',o',k',l',s',t',jj,yy,ut,ul,uq,xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un,uI,uS,uL,uJ,uU,uK,uB,uO,uα,uβ,uγ,uδ,uε,uη,b₁,e₁,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux} Prow →
    InducedLabels.Supported Prow.R Prow.p Prow.z

end Langlands.Endoscopy.Tempered
