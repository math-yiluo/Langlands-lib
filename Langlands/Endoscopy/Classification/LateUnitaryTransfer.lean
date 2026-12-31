import Langlands.Endoscopy.Classification.LateDualTest
import Langlands.Endoscopy.Classification.LateUnitaryPair
import Langlands.Endoscopy.Classification.LateSupplementRows
import Langlands.Endoscopy.Classification.LateProductTests

/-! # Stable evaluation on the two simple unitary embeddings -/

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
/-- The ordinary test belongs to the first embedding. Only even degrees
require an enlarged comparison at the repeated block. -/
def UnitaryOrigin {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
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
      (_ : Module ℂ M) (G : UnitaryPair k k' M) (standard : Tests J k →ₗ[ℂ] ℂ) (f₀ : Tests J k),
      H = ⟨S.Y k.val, (S.M k.val).T.transfer.val, C' (P.t ψ) k.val, includeTest k f₀⟩ ∧
      standard f₀ = t₀ ∧
      G.Spans.{a,c₁,c₂,c₃,b,n,q} ranks ψ C₀ (Slice.scalar (s := D.blocks) (k := x.G.kind) •
        (h.epsilon (arthur D.blocks x.G.kind).val • standard)) ∧
      (Even x.G.degree → ∃ (i₀ : D.blocks.Index) (U : Type p) (first : U → ℂ)
      (Y : places.V → Supplement.System.{j,t,l,d,e}) (expansion : ∀ v, (Y v).Expansion U M),
        PacketTable.SimpleLifts.Supplementary places i₀ ∧
        (∀ v, Supplement.Detects i₀ (places.aux v).localization →
          (Y v).LeadingTests ∧ (Y v).Relation (expansion v).c (expansion v).δ ∧
          Nonempty ((expansion v).TensorSeries.{j,t,l,d,e,p,q,α,β} first (G.other ψ))) ∧
        (i₀.val.degree < x.G.degree → ∃ u, first u ≠ 0) ∧
        (Subsingleton D.blocks.Index →
          (∀ v a b, (places.aux v).localization.family.iso.r a b → a = b) →
          (∃ pull : Tests J k → U, ∀ f, first (pull f) = value ψ k f) ∧
          ∃ v, Nonempty ((places.aux v).DualTest standard G.left)))

end Late.Siegel
open Late Late.Siegel

/-- Stable formula and isolation on the specified test, with vanishing on
the entire second symmetric space for the same comparison. -/
def LateUnitaryTransferStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    {R : PairFactors D.blocks} (h : R.Signs)
    {F : Type} [Field F] [NumberField F] [Algebra F D.E] {C : CuspidalData.{a}} {Z : HeckeStage F}
    (P : HeckeParameter Z D.E C x.G.degree) (emb : Late.CuspidalEmbedding D.c C)
    (ranks : HeckeRanks F D.E C) (H : Late.TransferredClass Z) (t₀ : ℂ),
    let ψ := emb.parameter D.blocks A.degree
    let stable := H.Y.component H.map H.classes (P.c ψ)
    let c := Slice.scalar (s := D.blocks) (k := x.G.kind)
    let ε := h.epsilon (arthur D.blocks x.G.kind).val
    x.G.kind = .unitary → ranks.Below x.G.degree → P.Separates → Function.Injective P.c →
    UnitaryOrigin.{u,v,w,i,g,r,o,a,b,n,j,t,l,d,e,p,q,c₁,c₂,c₃,α,β} A h P emb ranks H t₀ →
      stable H.test = c * (ε * t₀) ∧ IsolatedSimple.{a,b} P ψ (stable H.test) (c * (ε * t₀)) ∧
      ∃ (E : Type b) (V : Type n) (_ : Group V) (_ : TopologicalSpace V)
        (L : TwistedMatrixLGroup V) (a₀ : V → ComplexGL L.n) (S : HeckeSystem Z E)
        (C₀ : ℝ → Z.U.ClassParts Z.D) (C' : ℝ → S.Classes)
        (J : S.SimpleFamily P C' L a₀) (k k' : J.simple) (M : Type q) (_ : AddCommGroup M)
        (_ : Module ℂ M) (G : UnitaryPair k k' M) (standard : Tests J k →ₗ[ℂ] ℂ) (f₀ : Tests J k),
        S.Specializes P id C₀ C' ∧
        H = ⟨S.Y k.val, (S.M k.val).T.transfer.val, C' (P.t ψ) k.val, includeTest k f₀⟩ ∧
        standard f₀ = t₀ ∧ G.other ψ = 0 ∧ value ψ k = c • (ε • standard) ∧ value ψ k' = 0

end Langlands.Endoscopy.Classification
