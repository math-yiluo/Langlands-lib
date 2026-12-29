import Langlands.Stabilization.Geometric.UnipotentFiniteProjection

/-! # Original factors of stable identity labels at an added place -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}

namespace CoefficientCase.Enlargement.Coverage

variable {A : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W} (h : Y.Coverage)

/-- Project an image over the identity and give zero on other parts and
on an absent image. -/
def restrictImage : Option Y.D.ΔE → Option A.D.ΔE
  | none => none
  | some x => if hx : A.ζ.IsUnipotentPart W x.1 then some (h.projectIdentity ⟨x,hx⟩).1.val else none

def original (f : A.T.space) (x : Option Y.D.ΔE) : OriginalFactor F :=
  ⟨A.setting,f,h.restrictImage x⟩

theorem restrict_product (y : A.D.ΔE) (k : Y.I.Stable)
    (hy : A.ζ.IsUnipotentPart W (Y.I.productE y k).1) :
    h.restrictImage (some (Y.I.productE y k)) = some y := by
  rw [restrictImage,dite_eq_left hy]
  exact congrArg some (h.projectIdentity_of_product ⟨_,hy⟩ y k rfl).1

theorem direct (hn : Y.StableTensor) (d : {d : ↥Y.D.Δ // A.ζ.IsUnipotentPart W d.val.1})
    (f : A.T.space) : (h.original f (some d.val.val)).Represents
      (some ⟨A.setting,f,(h.projectStable hn d).1.val⟩) := by
  have e : h.restrictImage (some d.val.val) = some (h.projectStable hn d).1.val.val := by
    rw [restrictImage,dite_eq_left d.property]
    rfl
  unfold original
  rw [e]
  exact .direct _ (by simp)

end CoefficientCase.Enlargement.Coverage

namespace RealizedTransfer.Level.Realizes

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)

include r in
/-- Only the added places must avoid the exceptional set for unit matching. -/
theorem units_outside (N : Finset (Place F)) (hu : A.data.matrix.FundamentalLemma N)
    (hout : Disjoint (W \ V) N) : (u,v) ∈ insertedPairs P Q := by
  apply Submodule.subset_span
  refine ⟨A.setup.source.unit,A.setup.target.unit,?_,?_,?_⟩
  · rintro (_|p) h hn
    · exact (hn (none_mem_blocks V)).elim
    · have hp := mt (some_mem_blocks V p).mpr hn
      have he : Sum.inr p ∉ A.data.exceptional := fun e => hp (A.good e)
      have hn' : Sum.inr p ∉ N := Finset.disjoint_left.mp hout
        (Finset.mem_sdiff.mpr ⟨(some_mem_blocks W p).mp h,hp⟩)
      exact (A.data.matrix.finiteMatch_iff p _ _).mp (hu p hn' _ _
        (A.setup.source.unit_spec (A.data.sourceGood p he).1)
        (A.setup.target.unit_spec (A.data.targetGood p he).1))
  · rw [r.sourceUnit]
    funext x
    apply Finset.prod_congr rfl
    rintro ⟨w|p,hp⟩ _ <;> rfl
  · rw [r.targetUnit]
    funext x
    apply Finset.prod_congr rfl
    rintro ⟨w|p,hp⟩ _
    · rfl
    · have hgood := (A.data.targetGood p (fun e => (Finset.mem_sdiff.mp hp).2 (A.good e))).1
      simp only [LocalLabels.insertedValue,LocalLabels.unitAt,
        Langlands.Stabilization.Ordinary.RealizedLevels.Target.block_unit A.setup hgood]

variable (H : A.data.matrix.LocalTransfer) (surj : Function.Surjective A.src)
    (ha : A.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P hs))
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

include r H surj ha hb ht hi ta tb in
theorem restrict_image (vis : B.image d.val ≠ none ∨ AddedVisible P J (hq.projectStable hn d).2) :
    A.image (hq.projectStable hn d).1.val = ho.restrictImage (B.image d.val) ∧
    ∀ y k, B.image d.val = some (I.productE y k) → ∀ t ∈ insertedPairs P Q,
      J.stableOrbital (hq.projectStable hn d).2 t.2 = I.stableOrbital k t.1 := by
  let a := hq.projectStable hn d
  have ea : J.productE a.1.val.val a.2 = d.val.val := hq.projectStable_spec hn d
  have hd : J.productE a.1.val.val a.2 ∈ B.basis.Δ := ea.symm ▸ d.val.property
  have hu : A.setup.targetCharacter.IsUnipotentPart W (J.productE a.1.val.val a.2).1 := by
    rw [ea]; exact d.property
  have ed : (⟨_,hd⟩ : ↥B.basis.Δ) = d.val := Subtype.ext ea
  cases e : B.image d.val with
  | none =>
    exact ⟨r.finite_absent H surj ha hb J a.1.val a.2 hd hu I (by rw [ed,e]) (vis.resolve_left (not_not.mpr e)),
      fun _ _ he => by cases he⟩
  | some x =>
    have hx : ζ.IsUnipotentPart W x.1 := (tb.preservesIdentity d.val x e).mp d.property
    let b := ho.projectIdentity ⟨x,hx⟩
    have eb : I.productE b.1.val b.2 = x := ho.projectIdentity_spec ⟨x,hx⟩
    have hk := I.detects hs hi b.2 (ho.products.stable_ne_zero ho.independent b.1.val b.2)
    have hp := r.finite_project H hs ht surj ha hb J a.1.val a.2 hd hu I b.1.val b.2
      (by rw [eb]; exact hx) (by rw [ed,eb,e]) b.1.property
      (fun z he => (ta.preservesIdentity a.1.val z he).mp a.1.property) hk
    constructor
    · rw [CoefficientCase.Enlargement.Coverage.restrictImage,dite_eq_left hx]
      exact hp.1
    · intro y k he
      have ek : b.2 = k := (ho.projectIdentity_of_product ⟨x,hx⟩ y k (Option.some.inj he).symm).2
      subst k
      exact hp.2

include r H surj ha hb ht hi ta tb in
/-- In a visible column, or a flag with nonzero auxiliary unit, the
original factor is represented by the projected stable label. -/
theorem represents_outside (N : Finset (Place F)) (hu : A.data.matrix.FundamentalLemma N)
    (hout : Disjoint (W \ V) N)
    (hv : B.image d.val ≠ none ∨ J.stableUnramifiedOrbital v (hq.projectStable hn d).2 ≠ 0)
    {f : T.space} {g : A.tests.space} (hm : A.Match f g) :
    (ho.original f (B.image d.val)).Represents
      (some ⟨⟨A.setup.aux.H,A.setup.central.torus,A.setup.targetCharacter,V,A.tests,A.basis⟩,
        g,(hq.projectStable hn d).1.val⟩) := by
  have e := (r.restrict_image H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn d
    (hv.imp_right fun he => ⟨(u,v),r.units_outside N hu hout,he⟩)).1
  unfold CoefficientCase.Enlargement.Coverage.original
  rw [← e]
  have hg : g - g ∈ A.basis.stablyNull := by rw [sub_self]; exact Submodule.zero_mem _
  exact OriginalFactor.Represents.transfer (A := ⟨S.G,Z,ζ,V,T,D⟩) (A.auxiliary hR hQ hP)
    (A.finite_basis H ha hR hQ hP) hm (hq.projectStable hn d).1.val hg

end RealizedTransfer.Level.Realizes
end Langlands.Stabilization.Geometric
