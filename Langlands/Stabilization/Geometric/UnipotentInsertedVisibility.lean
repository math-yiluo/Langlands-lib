import Langlands.Stabilization.Geometric.UnipotentProjectedLabels

/-! # Visibility of a stable product on transferred tests -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

namespace Descent.BasisTransport

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- The linear functional of a possible transfer image, including zero. -/
def imageForm (D : DistributionBasis ζ V T) : Option D.ΔE → T.space →ₗ[ℂ] ℂ
  | none => 0
  | some x => D.endoscopic x

theorem imageForm_apply (x : Option D.ΔE) (f : T.space) :
    imageForm D x f = D.blockSum (imageBlocks D x) f := by
  rw [image_eval]
  cases x <;> rfl

end Descent.BasisTransport

namespace RealizedTransfer.Level

open GeometricRange Descent.BasisTransport PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}

/-- The added auxiliary distribution is detected on the target projection
of the span of locally matching pairs. -/
def AddedVisible (P : GlobalCentralTorus.UnramifiedProduct D E) (J : Q.Indexed) (l : J.Stable) : Prop :=
  ∃ t ∈ insertedPairs P Q, J.stableOrbital l t.2 ≠ 0

theorem AddedVisible.normalized {J : Q.Indexed} {l : J.Stable} (h : AddedVisible P J l) :
    ∃ t ∈ insertedPairs P Q, J.stableOrbital l t.2 = 1 := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨(J.stableOrbital l t.2)⁻¹ • t,Submodule.smul_mem _ _ ht,?_⟩
  change J.stableOrbital l ((J.stableOrbital l t.2)⁻¹ • t.2) = 1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ he]

namespace Realizes

variable {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v) (H : A.data.Hypotheses)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (hb : ((B.entry P.subset).auxiliary hR hQ hP).MatchesBasis)
    (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} A.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    (d : {d : ↥B.basis.Δ // A.setup.targetCharacter.IsUnipotentPart W d.val.1})

include r H hb tb ho hq hn in
/-- Test an inserted tensor against one stable label over the identity.
This includes the case of an absent image at the enlarged level. -/
theorem inserted_tensor {f : T.space} {g : A.tests.space} (hm : A.Match f g)
    (t : P.tests × Q.tests) (ht : t ∈ insertedPairs P Q) :
    B.basis.endoscopic d.val.val (Q.tensor g t.2) =
      E.blockSum (imageBlocks E (B.image d.val)) (P.tensor f t.1) := by
  obtain ⟨x,z,rfl,hxz,hg⟩ := hm
  let a := hq.projectStable hn d
  have ea : J.productE a.1.val.val a.2 = d.val.val := hq.projectStable_spec hn d
  have hu : A.setup.targetCharacter.IsUnipotentPart W (J.productE a.1.val.val a.2).1 := by
    rw [ea]; exact d.property
  have hz : A.basis.endoscopic a.1.val.val g = A.basis.endoscopic a.1.val.val (A.tgt z) := by
    have he : A.basis.endoscopic a.1.val.val (g - A.tgt z) = 0 := a.1.val.property hg
    rwa [map_sub,sub_eq_zero] at he
  rw [← imageForm_apply]
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,j,hij,hs,ht⟩ := ht
    let X := transition i (blocks_mono P.subset) x
    let Y := transition j (blocks_mono P.subset) z
    have hXY : IsTransferAt A.data W X Y :=
      ⟨A.good.trans P.subset,(A.data.inputs H).matchesAt_insert (blocks_mono P.subset) i j hij hxz.2⟩
    have large : (B.entry P.subset).Match (B.src X) (B.tgt Y) := ⟨X,Y,rfl,hXY,by simp [entry]⟩
    have el : B.basis.endoscopic d.val.val (B.tgt Y) =
        E.blockSum (imageBlocks E (B.image d.val)) (B.src X) :=
      (hb _ _ large d.val).trans (image_eval _ _).symm
    have et := (LocalLabels.ofLevels A.setup.targetLevels A.setup.targetCharacter).eval_insert
      Q J a.1.val.val a.2 hu (fun p => TargetLevels.block A.setup p (j p)) (TargetLevels.toLevels A.setup V z)
      t.2 ht (A.tgt z) (r.tgtV z) (B.tgt Y) (by
        rw [r.tgtW,TargetLevels.geometric_toLevels]
        unfold Y
        rw [TargetLevels.toLevels_insert A.setup P.subset])
    rw [← ea,J.productE_apply,hz,← et,ea,el,← imageForm_apply]
    cases he : B.image d.val with
    | none => rfl
    | some b =>
      have hbu : ζ.IsUnipotentPart W b.1 := (tb.preservesIdentity d.val b he).mp d.property
      obtain ⟨y,k,ep,_⟩ := ho.decompose b hbu
      have ep' : I.productE y k = b := ep
      have hy' : ζ.IsUnipotentPart W (I.productE y k).1 := by rw [ep']; exact hbu
      change E.endoscopic b (B.src X) = E.endoscopic b (P.tensor (A.src x) t.1)
      rw [← ep',I.productE_apply]
      exact (LocalLabels.ofLevels A.setup.sourceLevels ζ).eval_insert P I y k hy' i x t.1 hs
        (A.src x) (r.srcV x) (B.src X) (r.srcW X)
  | zero => simp
  | add t t' _ _ e e' =>
    simp only [Prod.snd_add,Prod.fst_add,map_add,e,e']
  | smul z t _ e =>
    change B.basis.endoscopic d.val.val (Q.tensor g (z • t.2)) =
      imageForm E (B.image d.val) (P.tensor (A.src x) (z • t.1))
    rw [map_smul,map_smul,map_smul,map_smul,e]

include r H hb tb ho hq hn in
theorem inserted_match {f : T.space} {g : A.tests.space} (hm : A.Match f g)
    (t : P.tests × Q.tests) (ht : t ∈ insertedPairs P Q) {g' : B.tests.space}
    (hm' : (B.entry P.subset).Match (P.tensor f t.1) g') :
    B.basis.endoscopic d.val.val g' =
      A.basis.endoscopic (hq.projectStable hn d).1.val.val g * J.stableOrbital (hq.projectStable hn d).2 t.2 := by
  have e := r.inserted_tensor H hR hQ hP hb tb I J ho hq hn d hm t ht
  rw [image_eval] at e
  exact (hb _ _ hm' d.val).trans (e.symm.trans (hq.projectStable_eval hn d g t.2))

variable (hB : ((B.entry P.subset).auxiliary hR hQ hP).HasTransfer)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P hs))
    (ha : (A.auxiliary hR hQ hP).HasTransfer)

include r H hb tb ho hB ht hi ha in
theorem visible_iff : ((B.entry P.subset).auxiliary hR hQ hP).Visible d.val ↔
    (A.auxiliary hR hQ hP).Visible (hq.projectStable hn d).1.val ∧
      AddedVisible P J (hq.projectStable hn d).2 := by
  constructor
  · intro hv
    obtain ⟨x,ex⟩ := (AuxiliaryTransfer.visible_iff _ hB hb d.val).mp hv
    have hx : ζ.IsUnipotentPart W x.1 := (tb.preservesIdentity d.val x ex).mp d.property
    obtain ⟨y,k,ep,_⟩ := ho.decompose x hx
    have e : B.image d.val = some (I.productE y k) := ex.trans (congrArg some ep.symm)
    have hk := I.detects hs hi k (ho.products.stable_ne_zero ho.independent y k)
    obtain ⟨t,ht',et⟩ := normalized_pair P Q H hs ht I k hk
    obtain ⟨f,hf⟩ := DistributionBasis.exists_endoscopic_ne y
    obtain ⟨g,hg⟩ := ha.1 f
    have he := r.inserted_tensor H hR hQ hP hb tb I J ho hq hn d hg t ht'
    rw [e,image_eval] at he
    change B.basis.endoscopic d.val.val (Q.tensor g t.2) = E.endoscopic (I.productE y k) (P.tensor f t.1) at he
    rw [I.productE_apply,et,mul_one] at he
    have ne := (hq.projectStable_eval hn d g t.2).symm.trans_ne (he.trans_ne hf)
    exact ⟨⟨f,g,hg,left_ne_zero_of_mul ne⟩,t,ht',right_ne_zero_of_mul ne⟩
  · rintro ⟨⟨f,g,hg,hg'⟩,t,ht',he⟩
    obtain ⟨g',hg''⟩ := hB.1 (P.tensor f t.1)
    refine ⟨_,_,hg'',?_⟩
    exact (r.inserted_match H hR hQ hP hb tb I J ho hq hn d hg t ht' hg'').trans_ne
      (mul_ne_zero hg' he)

end Realizes
end RealizedTransfer.Level
end Langlands.Stabilization.Geometric
