import Langlands.Endoscopy.Global.AuxiliaryDualRechart
import Langlands.Endoscopy.Global.AuxiliaryDualSquare

/-! # Aligning inclusions on the original dual group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open ZDual

/-- Uniqueness up to conjugation of the continuous inclusion specified on the tori. -/
def Rigidity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {J L : MatrixLGroup (Field.absoluteGaloisGroup F)} (z : ZExtension G)
    (M : DualModel F z.H J) (N : DualModel F G L)
    (a : Choice F z.H) (b : Choice F G) (r : a.torus ⟶ b.torus),
    a.inclusion ≫ z.p = CommGroupScheme.groupHom r ≫ b.inclusion →
    ∀ i j : L.dual →* J.dual, Continuous i → Function.Injective i →
      Continuous j → Function.Injective j →
      (∀ x, i (torusPoint N b x) = torusPoint M a (dualPullback a b
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)) →
      (∀ x, j (torusPoint N b x) = torusPoint M a (dualPullback a b
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)) →
      ∃ u : J.dual, ∀ y, i y = u * j y * u⁻¹

/-- A dual inclusion with an equivariant pair of pinned sections, allowing
conjugation of the second section. -/
def PinnedExtension : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {J L : MatrixLGroup (Field.absoluteGaloisGroup F)} (z : ZExtension G)
    (M : DualModel F z.H J) (N : DualModel F G L)
    (a : Choice F z.H) (b : Choice F G) (r : a.torus ⟶ b.torus),
    a.inclusion ≫ z.p = CommGroupScheme.groupHom r ≫ b.inclusion →
    ∀ (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
      (t : Field.absoluteGaloisGroup F →* ComplexGL J.n),
    IsSplittingSection N s → IsSplittingSection M t →
    ∃ (i : L.dual →* J.dual) (w : J.dual), Continuous i ∧ Function.Injective i ∧
      (∀ x, i (torusPoint N b x) = torusPoint M a (dualPullback a b
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)) ∧
      ∀ σ (x y : L.dual), s σ * x.val * (s σ)⁻¹ = y.val →
        turn t w σ * (i x).val * (turn t w σ)⁻¹ = (i y).val

section Conj

variable {H Y : Type} [Group H] [Group Y]

def conjugate (i : H →* Y) (u : Y) : H →* Y := (MulAut.conj u).toMonoidHom.comp i

theorem conjugate_continuous [TopologicalSpace H] [TopologicalSpace Y] [ContinuousMul Y]
    {i : H →* Y} (hi : Continuous i) (u : Y) : Continuous (conjugate i u) :=
  (continuous_const.mul hi).mul continuous_const

theorem conjugate_injective {i : H →* Y} (hi : Function.Injective i) (u : Y) :
    Function.Injective (conjugate i u) := (MulAut.conj u).injective.comp hi

private theorem restore {i j : H →* Y} {v w u : Y}
    (h : ∀ x, conjugate i v⁻¹ x = u * conjugate j w⁻¹ x * u⁻¹) :
    ∀ x, i x = conjugate j (v * u * w⁻¹) x := by
  intro x
  have he := h x
  simp only [conjugate, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv] at he ⊢
  calc
    _ = v * (v⁻¹ * i x * v) * v⁻¹ := by group
    _ = _ := by rw [he]; group

private theorem remove_conj {i : H →* Y} {v : Y} {x : H} {y : Y}
    (h : i x = v * y * v⁻¹) : conjugate i v⁻¹ x = y := by
  change v⁻¹ * i x * (v⁻¹)⁻¹ = y
  rw [h]
  group

end Conj

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
    {R : Realization D} {z t : ZExtension R.group.G}
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)} {M : DualModel F t.H L}

local notation "K" => AlgebraicClosure F
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F K)

def original (R : Realization D) : R.galoisL.dual →* D.datum.group :=
  (ZPair.source D.datum).ker.subtype.comp (sourceEquiv R).symm.toMonoidHom

theorem original_surj (x : D.datum.group) (hx : x.val.2 = 1) :
    ∃ h : R.galoisL.dual, original R h = x := by
  refine ⟨sourceEquiv R ⟨x, hx⟩, ?_⟩
  exact congrArg Subtype.val ((sourceEquiv R).symm_apply_apply ⟨x, hx⟩)

namespace Lift

variable (A : Lift R z)

/-- Restrict the given lift to its identity fibre. -/
def matrix : R.galoisL.dual →* A.L.dual :=
  ((targetEquiv S A.L).toMonoidHom.comp ((A.embedding.comp (original R)).codRestrict
    (ZPair.target (targetGroup S A.L)).ker (fun h => A.lies_over (original R h))))

theorem matrix_apply (h : R.galoisL.dual) :
    A.embedding (original R h) = includeTarget S A.L (A.matrix h) :=
  Subtype.ext (Prod.ext rfl (A.lies_over (original R h)))

theorem matrix_continuous : Continuous A.matrix := by
  have hc : Continuous (original R) :=
    continuous_subtype_val.comp (sourceEquiv_symm_closed R).continuous
  exact (continuous_subtype_val.comp (A.continuous.comp hc)).fst.subtype_mk _

theorem matrix_injective : Function.Injective A.matrix := by
  intro h k he
  have h' : A.embedding (original R h) = A.embedding (original R k) := by
    rw [matrix_apply, matrix_apply, he]
  exact (sourceEquiv R).symm.injective (Subtype.ext (A.injective h'))

theorem matrix_torus (b : Choice F z.H) (c : Choice F R.group.G) (r : b.torus ⟶ c.torus)
    (hr : b.inclusion ≫ z.p = CommGroupScheme.groupHom r ≫ c.inclusion) :
    ∃ u : A.L.dual, ∀ x, A.matrix (torusPoint R.dualModel c x) =
      u * torusPoint A.model b (dualPullback b c ((C).map r) x) * u⁻¹ := by
  obtain ⟨a, d, f, hf, h⟩ := A.dual
  refine move_torus z A.model R.dualModel A.matrix a d f hf.symm ?_ b c r hr
  intro x
  exact Subtype.ext (h x (original R (torusPoint R.dualModel d x)).property)

end Lift

def commonMatrix (I : MatrixInclusion R t M) : R.galoisL.dual →* L.dual :=
  I.i.codRestrict L.dual (fun h => I.le ⟨h, rfl⟩)

private theorem common_torus (I : MatrixInclusion R t M)
    (a : Choice F t.H) (c : Choice F R.group.G) (r : a.torus ⟶ c.torus)
    (hr : a.inclusion ≫ t.p = CommGroupScheme.groupHom r ≫ c.inclusion) :
    ∃ u : L.dual, ∀ x, commonMatrix I (torusPoint R.dualModel c x) =
      u * torusPoint M a (dualPullback a c ((C).map r) x) * u⁻¹ :=
  move_torus t M R.dualModel (commonMatrix I) (reference R t) I.torus I.r I.square.symm
    (fun x => Subtype.ext (I.on_torus x (torusPoint R.dualModel I.torus x).property)) a c r hr

set_option maxHeartbeats 2600000 in
/-- Align a map out of the auxiliary dual group with the fixed inclusion
on the original dual group. -/
theorem align_matrix (rigid : Rigidity) (A : Lift R z) (I : MatrixInclusion R t M)
    (p : t.H ⟶ z.H) (hp : p ≫ z.p = t.p)
    (a : Choice F t.H) (b : Choice F z.H) (r : a.torus ⟶ b.torus)
    (hr : a.inclusion ≫ p = CommGroupScheme.groupHom r ≫ b.inclusion)
    (i : A.L.dual →* L.dual) (hc : Continuous i) (hi : Function.Injective i)
    (ht : ∀ x, i (torusPoint A.model b x) = torusPoint M a (dualPullback a b ((C).map r) x)) :
    ∃ v : L.dual, ∀ x, commonMatrix I x = conjugate i v (A.matrix x) := by
  obtain ⟨c, f, hf⟩ := b.exists_torusFactorization I.torus z.p
  have hrf : a.inclusion ≫ t.p = CommGroupScheme.groupHom (r ≫ f) ≫ c.inclusion := by
    rw [← hp, ← Category.assoc, hr, Category.assoc, hf, ← Category.assoc]
    rfl
  obtain ⟨w, hw⟩ := A.matrix_torus b c f hf
  obtain ⟨v, hv⟩ := common_torus I a c (r ≫ f) hrf
  let j := i.comp A.matrix
  have hj (x : TorusDualPoints c) : j (torusPoint R.dualModel c x) =
      i w * torusPoint M a (dualPullback a c ((C).map (r ≫ f)) x) * (i w)⁻¹ := by
    dsimp only [j, MonoidHom.comp_apply]
    rw [hw, map_mul, map_mul, map_inv, ht]
    have h : dualPullback a b ((C).map r) (dualPullback b c ((C).map f) x) =
        dualPullback a c ((C).map (r ≫ f)) x := by
      refine MonoidHom.ext fun ν => ?_
      change x (ofAdd ((ν.toAdd ≫ (C).map r) ≫ (C).map f)) =
        x (ofAdd (ν.toAdd ≫ (C).map (r ≫ f)))
      rw [Category.assoc, (C).map_comp]
    rw [h]
  have hI : Continuous (commonMatrix I) := I.closed.continuous.subtype_mk _
  have hiI : Function.Injective (commonMatrix I) := fun _ _ h =>
    I.closed.injective (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := rigid t M R.dualModel a c (r ≫ f) hrf
    (conjugate (commonMatrix I) v⁻¹) (conjugate j (i w)⁻¹)
    (conjugate_continuous hI _) (conjugate_injective hiI _)
    (conjugate_continuous (i := j) (hc.comp A.matrix_continuous) _)
    (conjugate_injective (i := j) (hi.comp A.matrix_injective) _)
    (fun x => remove_conj (hv x)) (fun x => remove_conj (hj x))
  exact ⟨v * u * (i w)⁻¹, restore (i := commonMatrix I) (j := j) (v := v) (w := i w) (u := u) hu⟩

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
