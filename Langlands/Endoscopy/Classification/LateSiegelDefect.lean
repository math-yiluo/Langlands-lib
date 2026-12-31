import Langlands.Endoscopy.Classification.LateDualTest
import Langlands.Endoscopy.Classification.LateSiegelComparison
import Langlands.Endoscopy.Classification.LateSupplementRows
import Langlands.Endoscopy.Classification.LateProductTests

/-! # The exceptional simple transfer at the globalized parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet
universe u v w i g r o a b n j t l d e p q c₁ c₂ c₃ α β

namespace Late.Siegel

/-- The value on the second simple group, divided by its outer order, at
one preimage of the specified Levi test. -/
def Pair.other {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {C : CuspidalData.{a}} {N : ℕ} {Z : HeckeStage F}
    {P : HeckeParameter Z K C N} {E : Type b} {W : Type n} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a₀ : W → ComplexGL L.n} {B : HeckeSystem Z E}
    {C' : ℝ → B.Classes} {J : B.SimpleFamily P C' L a₀}
    {ψ : LinearParameters C N} {x y : J.simple} {M : Type q} [AddCommGroup M] [Module ℂ M]
    (G : Pair ψ x y M) (z : M) : ℂ :=
  (G.order y)⁻¹ * value ψ y (G.ontoRight z).choose

/-- The original test on the first member, the enlarged comparison with
the normalized second member, and inputs for the first factor of its
composite datum. -/
def Origin {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    {R : PairFactors D.blocks} (h : R.Signs)
    {F : Type} [Field F] [NumberField F] [Algebra F D.E] {C : CuspidalData.{a}} {Z : HeckeStage F}
    (P : HeckeParameter Z D.E C x.G.degree) (emb : CuspidalEmbedding D.c C)
    (ranks : HeckeRanks F D.E C) (H : TransferredClass Z) (t₀ : ℂ) : Prop :=
  let ψ := emb.parameter D.blocks A.degree
  ∃ (E : Type b) (V : Type n) (_ : Group V) (_ : TopologicalSpace V)
    (L : TwistedMatrixLGroup V) (a₀ : V → ComplexGL L.n) (S : HeckeSystem Z E)
    (I : ℝ → Z.D.space →ₗ[ℂ] ℂ) (U₀ : ℝ → Z.U.LevelParts Z.D) (W₀ : ℝ → S.Forms),
    S.Stabilizes I U₀ W₀ ∧ ∀ C₀ U' C', S.Expansions I U₀ W₀ C₀ U' C' →
    ∃ (J : S.SimpleFamily P C' L a₀) (k k' : J.simple) (M : Type q) (_ : AddCommGroup M)
      (_ : Module ℂ M) (G : Pair ψ k k' M) (standard : Tests J k →ₗ[ℂ] ℂ) (f₀ : Tests J k)
      (i₀ : D.blocks.Index) (U : Type p) (first : U → ℂ)
      (Y : places.V → Supplement.System.{j,t,l,d,e}) (expansion : ∀ v, (Y v).Expansion U M),
      H = ⟨S.Y k.val, (S.M k.val).T.transfer.val, C' (P.t ψ) k.val, includeTest k f₀⟩ ∧
      standard f₀ = t₀ ∧
      G.Spans.{a,c₁,c₂,c₃,b,n,q} ranks C₀ (Slice.scalar (s := D.blocks) (k := x.G.kind) •
        (h.epsilon (arthur D.blocks x.G.kind).val • standard)) ∧
      PacketTable.SimpleLifts.Supplementary places i₀ ∧
      (∀ v, Supplement.Detects i₀ (places.aux v).localization →
        (Y v).LeadingTests ∧ (Y v).Relation (expansion v).c (expansion v).δ ∧
        Nonempty ((expansion v).TensorSeries.{j,t,l,d,e,p,q,α,β} first G.other)) ∧
      (i₀.val.degree < x.G.degree → ∃ u, first u ≠ 0) ∧
      (Subsingleton D.blocks.Index →
        (∀ v a b, (places.aux v).localization.family.iso.r a b → a = b) →
        G.order k = (orbitCount D.blocks x.G.kind : ℂ) ∧
        (∃ pull : Tests J k → U, ∀ f, first (pull f) = (G.order k)⁻¹ * value ψ k f) ∧
        ∃ v, Nonempty ((places.aux v).DualTest standard G.left))

end Late.Siegel

/-- The defect criterion and the principal stable evaluation on the very
class expansion and test of the ordinary comparison. -/
def LateSiegelDefectStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    {R : PairFactors D.blocks} (h : R.Signs)
    {F : Type} [Field F] [NumberField F] [Algebra F D.E] {C : CuspidalData.{a}} {Z : HeckeStage F}
    (P : HeckeParameter Z D.E C x.G.degree) (emb : Late.CuspidalEmbedding D.c C)
    (ranks : HeckeRanks F D.E C) (H : Late.TransferredClass Z) (t₀ : ℂ),
    let ψ := emb.parameter D.blocks A.degree
    let stable := H.Y.component H.map H.classes (P.c ψ)
    ranks.Below x.G.degree → P.Separates → Function.Injective P.c →
    Late.Siegel.Origin.{u,v,w,i,g,r,o,a,b,n,j,t,l,d,e,p,q,c₁,c₂,c₃,α,β} A h P emb ranks H t₀ →
      Late.Supplement.Defect.{u,v,w,i,g,r,o,j,t,l,d,e,p,q,0} places h
        (Y₀ := H.Y) stable H.test t₀ ∧
      stable H.test = Late.Slice.scalar (s := D.blocks) (k := x.G.kind) *
        (h.epsilon (Late.arthur D.blocks x.G.kind).val * t₀)

end Langlands.Endoscopy.Classification
