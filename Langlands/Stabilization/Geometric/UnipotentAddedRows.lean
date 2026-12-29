import Langlands.Stabilization.Geometric.UnipotentProjectedFactors
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Recovering the added transfer row from finite matching pairs -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}

namespace CoefficientCase.Enlargement.Coverage

variable {A : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W} (h : Y.Coverage)

include h in
/-- Fixing one original extended label suffices to distinguish the added
indices by their transfer rows. -/
theorem transferRow_injective (x : A.D.ΔE) : Function.Injective Y.I.transferRow := by
  intro k l e
  have he : Y.D.transfer (Y.I.productE x k) = Y.D.transfer (Y.I.productE x l) := by
    ext a
    by_cases ha : ∃ t : A.D.Γ × A.Z.unramifiedClasses A.V W, Y.I.product t.1 t.2 = a
    · obtain ⟨⟨d,i⟩,rfl⟩ := ha
      rw [h.products.transfer h.independent,h.products.transfer h.independent,e]
    · have hz (b) : Y.D.transfer (Y.I.productE x b) a = 0 :=
        Finsupp.notMem_support_iff.mp fun hm => ha (h.products.product_of_mem transferRows x b hm)
      rw [hz,hz]
  let d := Y.I.productE x k
  have hd : Y.I.productE x l = d := by
    by_contra hn
    have ht := (transferRows Y.D).2.2.2.2.2 (Y.I.productE x k) d
    rw [he,(transferRows Y.D).2.2.2.2.2,Finsupp.single_eq_of_ne (Ne.symm hn),
      Finsupp.single_eq_same] at ht
    exact zero_ne_one ht
  exact (Prod.mk.inj (show (x,k) = (x,l) from Y.I.productE_injective hd.symm)).2

end CoefficientCase.Enlargement.Coverage

namespace RealizedTransfer.Level

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    (H : A.data.matrix.LocalTransfer) (hs : finiteHecke ζ (W \ V) ≤ P.tests)
    (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P hs))

/-- Transfer of the added distribution to a bounded row on the source,
expressed just on the span of matching pairs at the extra places. -/
def AddedRow (P : GlobalCentralTorus.UnramifiedProduct D E) (J : Q.Indexed) (l : J.Stable)
    (w : Z.unramifiedClasses V W →₀ ℂ) : Prop :=
  ∀ t ∈ insertedPairs P Q, J.stableOrbital l t.2 = w.sum fun k a => a * P.orbital k t.1

namespace AddedRow

variable {J : Q.Indexed} {l : J.Stable} {w w' : Z.unramifiedClasses V W →₀ ℂ}

include H ht hi in
theorem unique (h : AddedRow P J l w) (h' : AddedRow P J l w') : w = w' := by
  have hle : finiteHecke ζ (W \ V) ≤
      (insertedPairs P Q).map (P.tests.subtype.comp (LinearMap.fst ℂ P.tests Q.tests)) := by
    rw [← LocalLabels.insertedHecke_eq A.setup.sourceLevels ζ (W := W \ V)
      (fun v hv => (Finset.mem_sdiff.mp hv).2 (T.arch v))
      (fun p hp => (A.data.sourceGood p (fun e => (Finset.mem_sdiff.mp hp).2 (A.good e))).1)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(finiteLift H hs ht a).property,rfl⟩
  apply hi
  ext g
  obtain ⟨t,hm,he⟩ := hle g.property
  have et : t.1 = Submodule.inclusion hs g := Subtype.ext he
  have hw := (h t hm).symm.trans (h' t hm)
  rw [et] at hw
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul]
  exact hw

include H ht hi in
theorem visible_iff (h : AddedRow P J l w) : AddedVisible P J l ↔ w ≠ 0 := by
  constructor
  · rintro ⟨t,hm,hn⟩ rfl
    exact hn (by rw [h t hm]; simp)
  · intro hn
    by_contra hv
    apply hn
    apply h.unique H hs ht hi
    intro t hm
    have hz : J.stableOrbital l t.2 = 0 := not_ne_iff.mp fun hne => hv ⟨t,hm,hne⟩
    simp [hz]

end AddedRow

namespace Realizes

variable {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)
    (surj : Function.Surjective A.src) (ha : A.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ta : (A.auxiliary hR hQ hP).ToralImages) (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} A.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    (d : {d : ↥B.basis.Δ // A.setup.targetCharacter.IsUnipotentPart W d.val.1})

include r H surj ha hb ht hi ta tb ho in
/-- Characterize both factors of a present image by the original transfer
and the added transfer row. No unit is tested. -/
theorem image_product_iff (y : D.ΔE) (k : I.Stable) :
    B.image d.val = some (I.productE y k) ↔ A.image (hq.projectStable hn d).1.val = some y ∧
      AddedRow P J (hq.projectStable hn d).2 (I.transferRow k) := by
  have forward (z : D.ΔE) (i : I.Stable) (e : B.image d.val = some (I.productE z i)) :
      A.image (hq.projectStable hn d).1.val = some z ∧
      AddedRow P J (hq.projectStable hn d).2 (I.transferRow i) := by
    have h := r.restrict_image H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn d
      (.inl (by rw [e]; simp))
    refine ⟨h.1.trans ?_,fun t ht' => (h.2 z i e t ht').trans (I.transfer_law _ _)⟩
    rw [e]
    exact ho.restrict_product z i ((tb.preservesIdentity d.val _ e).mp d.property)
  refine ⟨forward y k,?_⟩
  rintro ⟨hy,hk⟩
  cases e : B.image d.val with
  | none =>
    have hnz : I.transferRow k ≠ 0 := by
      obtain ⟨g,hg⟩ := ho.products.stable_ne_zero ho.independent y k
      exact fun hz => hg (by change I.stableOrbital k g = 0; rw [I.transfer_law,hz]; simp)
    have vis := (hk.visible_iff H hs ht hi).mpr hnz
    have ht' := (r.restrict_image H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn d (.inr vis)).1
    rw [hy,e,CoefficientCase.Enlargement.Coverage.restrictImage] at ht'
    contradiction
  | some x =>
    let b := ho.projectIdentity ⟨x,(tb.preservesIdentity d.val x e).mp d.property⟩
    have ex : I.productE b.1.val b.2 = x := ho.projectIdentity_spec _
    have he := forward b.1.val b.2 (by rw [ex,e])
    have ey := Option.some.inj (he.1.symm.trans hy)
    have ek : b.2 = k := ho.transferRow_injective y (he.2.unique H hs ht hi hk)
    rw [← ex,ey,ek]

include r H surj ha hb ht hi ta tb ho in
theorem image_ne_iff :
    B.image d.val ≠ none ↔ A.image (hq.projectStable hn d).1.val ≠ none ∧
      AddedVisible P J (hq.projectStable hn d).2 := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp he
    let b := ho.projectIdentity ⟨x,(tb.preservesIdentity d.val x hx).mp d.property⟩
    have eb : I.productE b.1.val b.2 = x := ho.projectIdentity_spec _
    obtain ⟨hy,hk⟩ := (r.image_product_iff H hs ht hi surj ha hb hR hQ hP ta tb I J ho hq hn d
      b.1.val b.2).mp (by rw [eb,hx])
    refine ⟨by rw [hy]; simp,(hk.visible_iff H hs ht hi).mpr ?_⟩
    obtain ⟨g,hg⟩ := ho.products.stable_ne_zero ho.independent b.1.val b.2
    exact fun hz => hg (by change I.stableOrbital b.2 g = 0; rw [I.transfer_law,hz]; simp)
  · rintro ⟨hy,hk⟩ he
    apply hy
    rw [(r.restrict_image H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn d (.inr hk)).1,he]
    rfl

end Realizes
end RealizedTransfer.Level
end Langlands.Stabilization.Geometric
