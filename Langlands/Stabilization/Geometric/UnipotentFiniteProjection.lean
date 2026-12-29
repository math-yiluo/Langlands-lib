import Langlands.Stabilization.Geometric.UnipotentFiniteMatching

/-! # Projecting a transfer image using only matching on finite sets -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RealizedTransfer.Level

open GeometricRange Descent.BasisTransport PlaceProjection
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    (H : A.data.matrix.LocalTransfer)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)

/-- Choose representatives in the span of matching pairs for a pure
added source test. This uses local existence and no unit hypothesis. -/
def finiteLift (a : ∀ i, A.setup.source.Local i) : ↥(insertedPairs P Q) := by
  let b := fun i => (A.local_exists H i (a i)).choose
  have hw (w) (h : Sum.inl w ∈ W \ V) := (Finset.mem_sdiff.mp h).2 (T.arch w)
  let x : P.tests := ⟨_,hs (LocalLabels.inserted_mem A.setup.sourceLevels ζ hw a)⟩
  let y : Q.tests := ⟨_,ht (LocalLabels.inserted_mem A.setup.targetLevels A.setup.targetCharacter hw
    fun i => TargetLevels.block A.setup i (b i))⟩
  exact ⟨(x,y),Submodule.subset_span ⟨a,b,fun i _ _ => (A.local_exists H i (a i)).choose_spec,rfl,rfl⟩⟩

include H ht in
theorem finite_normalize (I : P.Indexed) (k : I.Stable)
    (hk : ∃ g : finiteHecke ζ (W \ V), I.stableOrbital k (Submodule.inclusion hs g) ≠ 0) :
    ∃ t ∈ insertedPairs P Q, I.stableOrbital k t.1 = 1 := by
  have hle : finiteHecke ζ (W \ V) ≤
      (insertedPairs P Q).map (P.tests.subtype.comp (LinearMap.fst ℂ P.tests Q.tests)) := by
    rw [← LocalLabels.insertedHecke_eq A.setup.sourceLevels ζ (W := W \ V)
      (fun w hw => (Finset.mem_sdiff.mp hw).2 (T.arch w))
      (fun p hp => (A.data.sourceGood p (fun e => (Finset.mem_sdiff.mp hp).2 (A.good e))).1)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(finiteLift H hs ht a).property,rfl⟩
  obtain ⟨g,hg⟩ := hk
  obtain ⟨t,hmem,he⟩ := hle g.property
  have e : t.1 = Submodule.inclusion hs g := Subtype.ext he
  refine ⟨(I.stableOrbital k t.1)⁻¹ • t,Submodule.smul_mem _ _ hmem,?_⟩
  change I.stableOrbital k ((I.stableOrbital k t.1)⁻¹ • t.1) = 1
  rw [map_smul,smul_eq_mul,e,inv_mul_cancel₀ hg]

namespace Realizes

variable {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)
    (surj : Function.Surjective A.src) (ha : A.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (J : Q.Indexed) (d : ↥A.basis.Δ) (l : J.Stable) (hd : J.productE d.val l ∈ B.basis.Δ)
    (hu : A.setup.targetCharacter.IsUnipotentPart W (J.productE d.val l).1)
    (I : P.Indexed)

include r H surj ha hb hu in
/-- Evaluate the image after insertion. The condition on products is
vacuous when the enlarged image is absent. -/
theorem finite_insert (hp : ∀ b, B.image ⟨J.productE d.val l,hd⟩ = some b →
      ∃ y k, I.productE y k = b ∧ ζ.IsUnipotentPart W b.1)
    (t : P.tests × Q.tests) (ht' : t ∈ insertedPairs P Q) (f : T.space) :
    J.stableOrbital l t.2 * imageForm D (A.image d) f =
      imageForm E (B.image ⟨J.productE d.val l,hd⟩) (P.tensor f t.1) := by
  obtain ⟨x,z,rfl,hxz⟩ := A.finite_match H surj f
  have eo := A.finite_eval ha hxz d
  induction ht' using Submodule.span_induction with
  | mem t ht' =>
    obtain ⟨a,b,hab,hs',ht'⟩ := ht'
    let X := transition a (blocks_mono P.subset) x
    let Y := transition b (blocks_mono P.subset) z
    have hXY := A.data.matrix.family.finitePairs_insert (blocks_mono P.subset) a b hab hxz
    have el : B.basis.endoscopic (J.productE d.val l) (B.tgt Y) =
        imageForm E (B.image ⟨J.productE d.val l,hd⟩) (B.src X) :=
      (B.entry P.subset).finite_eval hb hXY ⟨_,hd⟩
    have et := (LocalLabels.ofLevels A.setup.targetLevels A.setup.targetCharacter).eval_insert
      Q J d.val l hu (fun i => TargetLevels.block A.setup i (b i)) (TargetLevels.toLevels A.setup V z)
      t.2 ht' (A.tgt z) (r.tgtV z) (B.tgt Y) (by
        rw [r.tgtW,TargetLevels.geometric_toLevels]
        unfold Y
        rw [TargetLevels.toLevels_insert A.setup P.subset])
    rw [mul_comm,← eo,← et,el]
    cases he : B.image ⟨J.productE d.val l,hd⟩ with
    | none => rfl
    | some b' =>
      obtain ⟨y,k,rfl,hy⟩ := hp b' he
      change E.endoscopic (I.productE y k) (B.src X) = E.endoscopic (I.productE y k) (P.tensor (A.src x) t.1)
      rw [I.productE_apply]
      exact (LocalLabels.ofLevels A.setup.sourceLevels ζ).eval_insert P I y k hy a x t.1 hs'
        (A.src x) (r.srcV x) (B.src X) (r.srcW X)
  | zero => simp
  | add a b _ _ ea eb => simp only [Prod.snd_add,Prod.fst_add,map_add,add_mul,ea,eb]
  | smul z t _ e =>
    change J.stableOrbital l (z • t.2) * imageForm D (A.image d) (A.src x) =
      imageForm E (B.image ⟨_,hd⟩) (P.tensor (A.src x) (z • t.1))
    rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,e]

include r H surj ha hb hu ht in
theorem finite_project (y : D.ΔE) (k : I.Stable)
    (hy : ζ.IsUnipotentPart W (I.productE y k).1)
    (h : B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k))
    (hy₀ : ζ.IsUnipotentPart V y.1)
    (hp : ∀ b, A.image d = some b → ζ.IsUnipotentPart V b.1)
    (hk : ∃ g : finiteHecke ζ (W \ V), I.stableOrbital k (Submodule.inclusion hs g) ≠ 0) :
    A.image d = some y ∧ ∀ t ∈ insertedPairs P Q, J.stableOrbital l t.2 = I.stableOrbital k t.1 := by
  have eq (t : P.tests × Q.tests) (hm : t ∈ insertedPairs P Q) (f : T.space) :
      J.stableOrbital l t.2 * D.blockSum (imageBlocks D (A.image d)) f =
      I.stableOrbital k t.1 * D.blockSum (imageBlocks D (some y)) f := by
    have e := r.finite_insert H surj ha hb J d l hd hu I (by
      intro b he
      obtain rfl := Option.some.inj (h.symm.trans he)
      exact ⟨y,k,rfl,hy⟩) t hm f
    rw [h,imageForm_apply,imageForm] at e
    rw [I.productE_apply,mul_comm (D.endoscopic y f)] at e
    rw [image_eval (some y)]
    exact e
  obtain ⟨t,hm,he⟩ := finite_normalize H hs ht I k hk
  have e := (DistributionBasis.compare_normalized (A.image d) y (J.stableOrbital l t.2)
    (fun b hb => (hp b hb).unique hy₀) (fun f => by simpa only [he,one_mul] using eq t hm f)).1
  refine ⟨e,fun s hs' => ?_⟩
  obtain ⟨f,hf⟩ := DistributionBasis.exists_endoscopic_ne y
  have h' := eq s hs' f
  rw [e,image_eval] at h'
  exact mul_right_cancel₀ hf h'

include r H surj ha hb hu I in
/-- If the target projection of the matching span detects the added
factor, absence descends to the original level. -/
theorem finite_absent (h : B.image ⟨J.productE d.val l,hd⟩ = none) (hv : AddedVisible P J l) :
    A.image d = none := by
  obtain ⟨t,ht',he⟩ := hv
  cases e : A.image d with
  | none => rfl
  | some y =>
    obtain ⟨f,hf⟩ := DistributionBasis.exists_endoscopic_ne y
    have eq := r.finite_insert H surj ha hb J d l hd hu I (by simp [h]) t ht' f
    rw [e,h,imageForm,imageForm] at eq
    exact (mul_ne_zero he hf eq).elim

end Realizes
end Langlands.Stabilization.Geometric.RealizedTransfer.Level
