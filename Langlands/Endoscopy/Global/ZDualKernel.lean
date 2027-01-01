import Langlands.Endoscopy.Global.ZDualAction
import Langlands.Endoscopy.Global.CentreCoordinatesProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof

/-! # Closed dual inclusions in Weil kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor
open Langlands.Endoscopy.TwistedTransferFactor.CentreLattice
open Langlands.Endoscopy.TransferFactor (dualAct)
open Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.ZDual

local instance (Y : Type) [AddCommGroup Y] : TopologicalSpace (Points Y) :=
  evaluationTopology Y

section Kernel

variable {A W : Type} [Group A] [Group W] (B : Subgroup (A × W))
  (H : Subgroup A) (he : ∀ x : A, x ∈ H ↔ (x, (1 : W)) ∈ B)

abbrev snd : B →* W := (MonoidHom.snd A W).comp B.subtype

/-- Recover the matrix subgroup from the kernel of the second projection. -/
def kernelEquiv : (snd B).ker ≃* H where
  toFun x := ⟨x.val.val.1, (he _).mpr (by
    have hx : x.val.val.2 = 1 := x.property
    rw [← hx, Prod.mk.eta]
    exact x.val.property)⟩
  invFun y := ⟨⟨(y.val, 1), (he _).mp y.property⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show 1 = x.val.val.2 from (show x.val.val.2 = 1 from x.property).symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [TopologicalSpace A] [TopologicalSpace W]

def kernelHomeomorph : (snd B).ker ≃ₜ H where
  toEquiv := (kernelEquiv B H he).toEquiv
  continuous_toFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem closed_kernel [T1Space W] :
    IsClosedEmbedding ((snd B).ker.subtype : (snd B).ker → B) := by
  apply IsClosedEmbedding.subtypeVal
  exact (isClosed_singleton (x := (1 : W))).preimage
    (show Continuous (snd B) from continuous_snd.comp continuous_subtype_val)

end Kernel

section Centre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
  (hG : IsConnectedReductive G) (M : DualModel F G L)

local notation "K" => AlgebraicClosure F
local notation "ΠG" => fundamentalGroup F G K hG

open CentreCoordinates

theorem eval_ofCharacter (χ : Points ΠG) :
    centreEval hG M (ofCharacter hG M χ) = χ :=
  (centreEval hG M).apply_symm_apply χ

def characterHomeomorph : Points ΠG ≃ₜ Data.center L where
  toEquiv := (centreEval hG M).symm.toEquiv
  continuous_toFun := by
    apply (isInducing_centreEval hG M).continuous_iff.mpr
    change Continuous fun χ : Points ΠG => fun m =>
      centreEval hG M ((centreEval hG M).symm χ) (ofAdd m)
    simp only [MulEquiv.apply_symm_apply]
    exact continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact (isInducing_centreEval hG M).continuous

/-- The centre in matrix coordinates as a subgroup of the dual group. -/
def characterInclusion : Points ΠG →* L.dual :=
  ((Data.center L).subtype.comp (ofCharacter hG M)).codRestrict L.dual
    (fun χ => (ofCharacter hG M χ).property.1)

theorem characterInclusion_closed : IsClosedEmbedding (characterInclusion hG M) := by
  have hc : IsClosed (L.dual : Set (ComplexGL L.n)) :=
    M.closed.preimage (continuous_id.prodMk continuous_const)
  have hz : IsClosed (Data.center L : Set (ComplexGL L.n)) :=
    hc.inter (Set.isClosed_centralizer (L.dual : Set (ComplexGL L.n)))
  apply IsClosedEmbedding.of_comp (g := fun x : L.dual => x.val) IsEmbedding.subtypeVal
  exact hz.isClosedEmbedding_subtypeVal.comp (characterHomeomorph hG M).isClosedEmbedding

theorem characterInclusion_range : (characterInclusion hG M).range = Subgroup.center L.dual := by
  ext y
  rw [Subgroup.mem_center_iff]
  constructor
  · rintro ⟨χ, rfl⟩ x
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (ofCharacter hG M χ).property.2 x.val x.property)
  · intro hy
    let z : Data.center L := ⟨y.val, y.property, Subgroup.mem_centralizer_iff.mpr (fun x hx =>
      congrArg Subtype.val (hy ⟨x, hx⟩))⟩
    obtain ⟨χ, hχ⟩ := ofCharacter_surjective hG M z
    exact ⟨χ, Subtype.ext (congrArg (fun c : Data.center L => c.val) hχ)⟩

theorem characterInclusion_action {W : Type} [Group W] (q : W →* Field.absoluteGaloisGroup F)
    (w : W) (g : ComplexGL L.n) (hg : (g, q w) ∈ L.group) (χ : Points ΠG) :
    g * (characterInclusion hG M χ).val =
      (characterInclusion hG M (dualAct q (fundamentalGroupGalois F G K hG) w χ)).val * g := by
  let ρ := fundamentalGroupGalois F G K hG
  obtain ⟨y, hy, he⟩ := centreEval_action hG M _ hg (ofCharacter hG M χ)
  have hey : centreEval hG M y = dualAct q ρ w χ := by
    refine MonoidHom.ext fun ν => ?_
    induction ν using Multiplicative.rec with
    | ofAdd ν =>
      have ht := he (ρ (q w)⁻¹ ν)
      change centreEval hG M y (ofAdd (ρ (q w) (ρ (q w)⁻¹ ν))) =
        centreEval hG M (ofCharacter hG M χ) (ofAdd (ρ (q w)⁻¹ ν)) at ht
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, eval_ofCharacter] at ht
      exact ht
  have hy' : ofCharacter hG M (dualAct q ρ w χ) = y := by
    rw [← hey, ofCharacter_centreEval]
  change g * (ofCharacter hG M χ).val = (ofCharacter hG M (dualAct q ρ w χ)).val * g
  rw [hy', hy]
  exact (inv_mul_cancel_right (g * (ofCharacter hG M χ).val) g).symm

/-- The same central element in every torus chart. -/
theorem characterInclusion_atChoice (b : Choice F G) (χ : Points ΠG) :
    (characterInclusion hG M χ).val = M.embed b (χ.comp
      ((b.comparison K (chosenChoice F G hG)).comp (b.projection K)).toAddMonoidHom.toMultiplicative) := by
  let c := chosenChoice F G hG
  obtain ⟨x, e, hx, he⟩ := ((algebraicFundamentalGroupComparison F K G hG).1 b c).2.1
  obtain ⟨g, hg, hg'⟩ := (M.compare b c e).mp ⟨x, hx⟩
  have ht : dualPullback b c e.hom (pullback hG χ) =
      χ.comp ((b.comparison K c).comp (b.projection K)).toAddMonoidHom.toMultiplicative := by
    refine MonoidHom.ext fun ν => ?_
    exact congrArg (fun y => χ (ofAdd y)) (he ν.toAdd).symm
  rw [← ht, ← hg']
  change (ofCharacter hG M χ).val = g * (ofCharacter hG M χ).val * g⁻¹
  rw [Subgroup.mem_centralizer_iff.mp (ofCharacter hG M χ).property.2 g hg, mul_inv_cancel_right]

theorem characterInclusion_map {L₁ : MatrixLGroup (Field.absoluteGaloisGroup F)}
    (z : ZExtension G) (M₁ : DualModel F z.H L₁)
    (b : Choice F G) (r : (chosenChoice F z.H z.isZExtension.source_reductive).torus ⟶ b.torus)
    (hr : CommGroupScheme.groupHom r ≫ b.inclusion =
      (chosenChoice F z.H z.isZExtension.source_reductive).inclusion ≫ z.p)
    (i : L.dual →* ComplexGL L₁.n)
    (hi : ∀ x (hx : M.embed b x ∈ L.dual), i ⟨_, hx⟩ =
      M₁.embed (chosenChoice F z.H z.isZExtension.source_reductive) (dualPullback
        (chosenChoice F z.H z.isZExtension.source_reductive) b
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r) x))
    (χ : Points ΠG) :
    (characterInclusion z.isZExtension.source_reductive M₁ (pull (projection K z) χ)).val =
      i (characterInclusion hG M χ) := by
  let a := chosenChoice F z.H z.isZExtension.source_reductive
  let c := chosenChoice F G hG
  let e := (CommGroupScheme.baseChange (algebraBaseMap F K)).map r
  have he : a.IsTorusFactorization K b z.p e := by
    change (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map z.p =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom r) ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map b.inclusion
    rw [← Functor.map_comp, ← Functor.map_comp, hr]
  have hm := (algebraicFundamentalGroupMap F K z.H G z.isZExtension.source_reductive hG
    a c z.p).2.1.2 b e he
  let x := χ.comp ((b.comparison K c).comp (b.projection K)).toAddMonoidHom.toMultiplicative
  have hx : M.embed b x ∈ L.dual := (M.isDual b).2.1 ⟨x, rfl⟩
  have hχ : characterInclusion hG M χ = ⟨_, hx⟩ :=
    Subtype.ext (characterInclusion_atChoice hG M b χ)
  rw [hχ, hi]
  apply congrArg (M₁.embed a)
  refine MonoidHom.ext fun ν => ?_
  exact congrArg (fun y => χ (ofAdd y)) (hm ν.toAdd)

end Centre

section Realization

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  (R : Realization D) (z : ZExtension R.group.G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

def sourceEquiv : (ZPair.source D.datum).ker ≃* R.galoisL.dual :=
  kernelEquiv D.datum.group R.galoisL.dual (fun x =>
    (SetLike.ext_iff.mp R.dual_eq x))

theorem sourceEquiv_closed : IsClosedEmbedding (sourceEquiv R) :=
  (kernelHomeomorph D.datum.group R.galoisL.dual
    (fun x => SetLike.ext_iff.mp R.dual_eq x)).isClosedEmbedding

theorem sourceEquiv_symm_closed : IsClosedEmbedding (sourceEquiv R).symm :=
  (kernelHomeomorph D.datum.group R.galoisL.dual
    (fun x => SetLike.ext_iff.mp R.dual_eq x)).symm.isClosedEmbedding

variable {L : MatrixLGroup (Field.absoluteGaloisGroup F)} (M : DualModel F z.H L)

abbrev targetGroup (S : Setting F) (L : MatrixLGroup Γ) :=
  L.weilPullback S.projection.toMonoidHom

def targetEquiv (S : Setting F) (L : MatrixLGroup Γ) :
    (ZPair.target (targetGroup S L)).ker ≃* L.dual :=
  kernelEquiv (targetGroup S L).group L.dual
    (fun x => SetLike.ext_iff.mp (dual_weilPullback L S.projection.toMonoidHom).symm x)

def includeTarget (S : Setting F) (L : MatrixLGroup Γ) :
    L.dual →* (targetGroup S L).group :=
  (ZPair.target (targetGroup S L)).ker.subtype.comp (targetEquiv S L).symm.toMonoidHom

theorem includeTarget_closed (S : Setting F) [T1Space S.W] (L : MatrixLGroup Γ) :
    IsClosedEmbedding (includeTarget S L) :=
  (closed_kernel (targetGroup S L).group).comp
    (kernelHomeomorph (targetGroup S L).group L.dual
      (fun x => SetLike.ext_iff.mp (dual_weilPullback L S.projection.toMonoidHom).symm x)).symm.isClosedEmbedding

def pullbackSection (S : Setting F) (s : Γ →* ComplexGL L.n)
    (hs : ∀ σ, (s σ, σ) ∈ L.group) : S.W →* (targetGroup S L).group :=
  ((s.comp S.projection.toMonoidHom).prod (MonoidHom.id S.W)).codRestrict
    (targetGroup S L).group (fun w => hs (S.projection w))

def old : Points (ZPair.Old K z) →* (ZPair.source D.datum).ker :=
  (sourceEquiv R).symm.toMonoidHom.comp
    (characterInclusion z.isZExtension.target_reductive R.dualModel)

def new : Points (ZPair.New K z) →* (targetGroup S L).group :=
  (includeTarget S L).comp (characterInclusion z.isZExtension.source_reductive M)

theorem old_range : (old R z).range = Subgroup.center (ZPair.source D.datum).ker := by
  rw [old, MonoidHom.range_comp, characterInclusion_range]
  exact Subgroup.map_center_eq (sourceEquiv R).symm

theorem new_range :
    (new R z M).range =
      (Subgroup.center (ZPair.target (targetGroup S L)).ker).map
        (ZPair.target (targetGroup S L)).ker.subtype := by
  rw [new, includeTarget, MonoidHom.range_comp, characterInclusion_range, ← Subgroup.map_map]
  rw [show (Subgroup.center L.dual).map (targetEquiv S L).symm.toMonoidHom =
    Subgroup.center (ZPair.target (targetGroup S L)).ker from
      Subgroup.map_center_eq (targetEquiv S L).symm]

abbrev reference := chosenChoice F z.H z.isZExtension.source_reductive

/-- Matrix data before passing to the Weil groups. The source torus of the
z-extension is fixed to be the one presenting its fundamental group. -/
structure MatrixInclusion where
  i : R.galoisL.dual →* ComplexGL L.n
  closed : IsClosedEmbedding i
  le : i.range ≤ L.dual
  generate : ∀ y ∈ L.dual, ∃ (c : Data.center L) (h : R.galoisL.dual), y = c.val * i h
  action : Intertwines R.galoisL L i
  torus : Choice F R.group.G
  r : (reference R z).torus ⟶ torus.torus
  square : CommGroupScheme.groupHom r ≫ torus.inclusion = (reference R z).inclusion ≫ z.p
  on_torus : ∀ x (hx : R.dualModel.embed torus x ∈ R.galoisL.dual), i ⟨_, hx⟩ =
    M.embed (reference R z) (dualPullback (reference R z) torus
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r) x)

variable (A : MatrixInclusion R z M)

def inclusion : (ZPair.source D.datum).ker →* (targetGroup S L).group :=
  (includeTarget S L).comp
    ((A.i.codRestrict L.dual (fun h => A.le ⟨h, rfl⟩)).comp (sourceEquiv R).toMonoidHom)

theorem inclusion_closed [T1Space S.W] : IsClosedEmbedding (inclusion R z M A) := by
  have hc : IsClosedEmbedding (A.i.codRestrict L.dual (fun h => A.le ⟨h, rfl⟩)) :=
    IsClosedEmbedding.of_comp (g := fun x : L.dual => x.val) IsEmbedding.subtypeVal A.closed
  exact (includeTarget_closed S L).comp (hc.comp (sourceEquiv_closed R))

theorem inclusion_agree :
    (new R z M).comp (pull (projection K z)) =
      (inclusion R z M A).comp (old R z) := by
  refine MonoidHom.ext fun χ => ?_
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact characterInclusion_map z.isZExtension.target_reductive R.dualModel z M
    A.torus A.r A.square A.i A.on_torus χ

theorem inclusion_generate (y : (ZPair.target (targetGroup S L)).ker) :
    ∃ x h, y.val = new R z M x * inclusion R z M A h := by
  let v := targetEquiv S L y
  obtain ⟨c, h, he⟩ := A.generate v.val v.property
  obtain ⟨χ, hχ⟩ := CentreCoordinates.ofCharacter_surjective z.isZExtension.source_reductive M c
  refine ⟨χ, (sourceEquiv R).symm h, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rw [← hχ] at he
    exact he
  · change y.val.val.2 = (1 : S.W) * 1
    rw [one_mul]
    exact y.property

variable (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) (hs : IsSplittingSection M s)

/-- Assemble the matrix inclusion and the canonical centre coordinates. -/
def realization [T1Space S.W] :
    ZPair.DualRealization D.datum K z (targetGroup S L) where
  i := inclusion R z M A
  i_closed := inclusion_closed R z M A
  i_over _ := rfl
  old := old R z
  old_closed := (sourceEquiv_symm_closed R).comp
    (characterInclusion_closed z.isZExtension.target_reductive R.dualModel)
  old_range := old_range R z
  new := new R z M
  new_closed := (includeTarget_closed S L).comp
    (characterInclusion_closed z.isZExtension.source_reductive M)
  new_range := new_range R z M
  agree := inclusion_agree R z M A
  generate := inclusion_generate R z M A
  s := pullbackSection (L := L) S s hs.2.1
  s_continuous := ((hs.1.comp S.projection.continuous).prodMk continuous_id).subtype_mk _
  s_over _ := rfl

variable [T1Space S.W]

theorem realization_galois :
    ZPair.RespectsGalois (realization R z M A s hs) S.projection.toMonoidHom := by
  intro w χ
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact characterInclusion_action z.isZExtension.source_reductive M
      S.projection.toMonoidHom w (s (S.projection w)) (hs.2.1 _) χ
  · change w * 1 = 1 * w
    rw [mul_one, one_mul]

theorem realization_lift (w : S.W) :
    let d := realization R z M A s hs
    ∃ x : D.datum.group, ZPair.source D.datum x = w ∧
      ∀ h k : (ZPair.source D.datum).ker, x * h.val = k.val * x →
        d.s w * d.i h = d.i k * d.s w := by
  obtain ⟨g, hg, hact⟩ := A.action (S.projection w) _ (hs.2.1 _)
  obtain ⟨x, hx, hconj⟩ := datum_lift R w g hg
  refine ⟨x, hx, fun h k he => ?_⟩
  have hk : g * (sourceEquiv R h).val * g⁻¹ = (sourceEquiv R k).val := by
    rw [← hconj _ (sourceEquiv R h).property]
    have he' := congrArg (ZPair.matrix D.datum) he
    rw [map_mul, map_mul] at he'
    change x.val.1 * h.val.val.1 = k.val.val.1 * x.val.1 at he'
    change x.val.1 * h.val.val.1 * x.val.1⁻¹ = k.val.val.1
    rw [he', mul_inv_cancel_right]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact mul_inv_eq_iff_eq_mul.mp (hact _ _ hk)
  · change w * 1 = 1 * w
    rw [mul_one, one_mul]

theorem realization_torus (x : TorusDualPoints A.torus)
    (hx : (R.dualModel.embed A.torus x, (1 : S.W)) ∈ D.datum.group) :
    ((realization R z M A s hs).i ⟨⟨_, hx⟩, rfl⟩).val.1 =
      M.embed (reference R z) (dualPullback (reference R z) A.torus
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map A.r) x) :=
  A.on_torus x ((SetLike.ext_iff.mp R.dual_eq _).mpr hx)

end Realization

end Langlands.Endoscopy.Global.ZDual
