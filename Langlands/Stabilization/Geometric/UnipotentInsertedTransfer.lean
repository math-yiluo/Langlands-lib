import Langlands.Stabilization.Geometric.UnipotentTensorInsertion
import Langlands.Stabilization.Geometric.UnipotentUnitColumns

/-! # Comparing transfer images on matching finite factors -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

universe w u v

namespace Langlands.Endoscopy.Global.MatchingFamily.Inputs

variable {ι : Type w} {A B : OrbitalFamily.{w,u,v} ι} {M : MatchingFamily A B}
    {E V W : Finset ι} (H : M.Inputs E)

private theorem class_insert (h : V ⊆ W) (a : ∀ i, A.Local i) (x : A.At V) :
    A.classAt W (transition a h x) =
      transition (fun i => (A.atPlace i).classOf (a i)) h (A.classAt V x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simp only [map_smul,transition_tprod,OrbitalFamily.classAt,PiTensorProduct.map_tprod]
    congr 2
    funext i
    by_cases hi : i.val ∈ V <;> simp [extend,hi]
  | add x y hx hy => simp only [map_add,hx,hy]

include H in
/-- Only the new indices need matching factors. There is no hypothesis on
the values of the insertion families at the original indices. -/
theorem matchesAt_insert (h : V ⊆ W) (a : ∀ i, A.Local i) (b : ∀ i, B.Local i)
    (hab : ∀ i ∈ W, i ∉ V → M.MatchesLocal i (a i) (b i))
    {x : A.At V} {y : B.At V} (hxy : M.MatchesAt V x y) :
    M.MatchesAt W (transition a h x) (transition b h y) := by
  rw [H.matchesAt_iff,class_insert,class_insert,(H.matchesAt_iff _ _ _).mp hxy]
  generalize A.classAt V x = z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simp only [map_smul,transition_tprod,transferAt,PiTensorProduct.map_tprod]
    congr 2
    funext i
    by_cases hi : i.val ∈ V
    · simp [extend,hi]
    · simpa [extend,hi] using (H.matchesLocal_iff _ _ _).mp (hab i i.property hi)
  | add x y hx hy => simp only [map_add,hx,hy]

end Langlands.Endoscopy.Global.MatchingFamily.Inputs

namespace Langlands.Stabilization.Geometric.RealizedTransfer.Level

open GeometricRange Descent.BasisTransport

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    (P : GlobalCentralTorus.UnramifiedProduct D E) (Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis)

/-- Span of pairs of actual added tests obtained from locally matching
blocks. The second function is expressed on the auxiliary group. -/
def insertedPairs : Submodule ℂ (P.tests × Q.tests) :=
  Submodule.span ℂ {t | ∃ (a : ∀ i, A.setup.source.Local i) (b : ∀ i, A.setup.target.Local i),
    (∀ i ∈ blocks W, i ∉ blocks V → A.data.matrix.family.MatchesLocal i (a i) (b i)) ∧
    t.1.val = (LocalLabels.ofLevels A.setup.sourceLevels ζ).inserted a (W \ V) ∧
    t.2.val = (LocalLabels.ofLevels A.setup.targetLevels A.setup.targetCharacter).inserted
      (fun i => TargetLevels.block A.setup i (b i)) (W \ V)}

namespace Realizes

variable {P Q} {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v) (H : A.data.Hypotheses)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ha : (A.auxiliary hR hQ hP).HasTransfer ∧ (A.auxiliary hR hQ hP).MatchesBasis)
    (hb : ((B.entry P.subset).auxiliary hR hQ hP).MatchesBasis)
    (J : Q.Indexed) (d : ↥A.basis.Δ) (l : J.Stable) (hd : J.productE d.val l ∈ B.basis.Δ)
    (hu : A.setup.targetCharacter.IsUnipotentPart W (J.productE d.val l).1)
    (I : P.Indexed) (y : D.ΔE) (k : I.Stable) (hy : ζ.IsUnipotentPart W (I.productE y k).1)
    (h : B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k))

include r H ha hb hu hy h in
theorem inserted_eval (t : P.tests × Q.tests) (ht : t ∈ insertedPairs P Q) (f : T.space) :
    J.stableOrbital l t.2 * D.blockSum (imageBlocks D (A.image d)) f =
      I.stableOrbital k t.1 * D.blockSum (imageBlocks D (some y)) f := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,b,hab,hs,ht⟩ := ht
    obtain ⟨_,x,z,hx,hxz,_⟩ := ha.1.1 f
    have old : A.Match f (A.tgt z) := ⟨x,z,hx,hxz,by simp⟩
    let X := transition a (blocks_mono P.subset) x
    let Y := transition b (blocks_mono P.subset) z
    have hXY : IsTransferAt A.data W X Y :=
      ⟨A.good.trans P.subset,(A.data.inputs H).matchesAt_insert (blocks_mono P.subset) a b hab hxz.2⟩
    have large : (B.entry P.subset).Match (B.src X) (B.tgt Y) := ⟨X,Y,rfl,hXY,by simp [entry]⟩
    have eo : A.basis.endoscopic d.val (A.tgt z) = D.blockSum (imageBlocks D (A.image d)) f :=
      (ha.2 _ _ old d).trans (image_eval _ _).symm
    have el : B.basis.endoscopic (J.productE d.val l) (B.tgt Y) =
        E.blockSum (imageBlocks E (B.image ⟨J.productE d.val l,hd⟩)) (B.src X) :=
      (hb _ _ large ⟨_,hd⟩).trans (image_eval _ _).symm
    have es := (LocalLabels.ofLevels A.setup.sourceLevels ζ).eval_insert P I y k hy a x t.1 hs
      (A.src x) (r.srcV x) (B.src X) (r.srcW X)
    have et := (LocalLabels.ofLevels A.setup.targetLevels A.setup.targetCharacter).eval_insert
      Q J d.val l hu (fun i => TargetLevels.block A.setup i (b i)) (TargetLevels.toLevels A.setup V z)
      t.2 ht (A.tgt z) (r.tgtV z) (B.tgt Y) (by
        rw [r.tgtW,TargetLevels.geometric_toLevels]
        unfold Y
        rw [TargetLevels.toLevels_insert A.setup P.subset])
    rw [h,image_eval] at el
    change B.basis.endoscopic (J.productE d.val l) (B.tgt Y) = E.endoscopic (I.productE y k) (B.src X) at el
    rw [et,es,eo,hx] at el
    rw [image_eval (some y)]
    exact (mul_comm _ _).trans (el.trans (mul_comm _ _))
  | zero => simp
  | add a b _ _ ea eb => simp only [Prod.snd_add,Prod.fst_add,map_add,add_mul,ea,eb]
  | smul z a _ ea =>
    change J.stableOrbital l (z • a.2) * D.blockSum (imageBlocks D (A.image d)) f =
      I.stableOrbital k (z • a.1) * D.blockSum (imageBlocks D (some y)) f
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,ea,mul_assoc]

include r H ha hb hu hy h in
/-- One detecting pair suffices to identify the original image, including
when the unit at the added places has value zero. -/
theorem image_of_inserted (hw : ζ.WeylConstant V) (hv : D.LocalVariation elliptic)
    (h₀ : ζ.IsUnipotentPart V y.1) (t : P.tests × Q.tests) (ht : t ∈ insertedPairs P Q)
    (hn : I.stableOrbital k t.1 ≠ 0) :
    A.image d = some y ∧ J.stableOrbital l t.2 = I.stableOrbital k t.1 := by
  have he := DistributionBasis.compare_weighted hw hv (A.image d) (some y) _ _
    (fun f _ => r.inserted_eval H hR hQ hP ha hb J d l hd hu I y k hy h t ht f) y.1 h₀ y.2
  rw [ite_eq_left (show some y = some ⟨y.1,y.2⟩ from rfl)] at he
  split at he
  · exact ⟨by assumption,he⟩
  · exact False.elim (hn he.symm)

end Realizes
end Langlands.Stabilization.Geometric.RealizedTransfer.Level
