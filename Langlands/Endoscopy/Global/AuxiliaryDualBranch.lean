import Langlands.Endoscopy.Global.AuxiliaryDualAlignment

/-! # The map from one auxiliary L-group to the common L-group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open ZDual

private theorem adjust {H : Type} [Group H] {v w c d t x y : H}
    (h : (w * t * w⁻¹) * x * (w * t * w⁻¹)⁻¹ = y) (he : v * w = c * d)
    (hx : v * x * v⁻¹ * c = c * (v * x * v⁻¹))
    (hy : v * y * v⁻¹ * c = c * (v * y * v⁻¹)) :
    (d * t * d⁻¹) * (v * x * v⁻¹) * (d * t * d⁻¹)⁻¹ = v * y * v⁻¹ := by
  have hd : d = c⁻¹ * (v * w) := by rw [he, inv_mul_cancel_left]
  calc
    _ = c⁻¹ * (v * (w * t * w⁻¹) * v⁻¹) * (c * (v * x * v⁻¹)) *
        c⁻¹ * (v * (w * t * w⁻¹) * v⁻¹)⁻¹ * c := by rw [hd]; group
    _ = c⁻¹ * (v * ((w * t * w⁻¹) * x * (w * t * w⁻¹)⁻¹) * v⁻¹) * c := by
      rw [← hx]; group
    _ = _ := by rw [h, mul_assoc, hy, inv_mul_cancel_left]

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
    {R : Realization D} {z z' u : ZExtension R.group.G}
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)} {M : DualModel F u.H L}

/-- The data from one projection, retaining the coordinates needed to
exhibit the torus and splitting formulas in a single common model. -/
structure Branch (A : Lift R z) (I : MatrixInclusion R u M)
    (P : CentralDualProjection S.projection.toMonoidHom M u.i)
    (t : Field.absoluteGaloisGroup F →* ComplexGL L.n) (q : u.H ⟶ z.H) where
  j : (targetGroup S A.L).group →* (targetGroup S L).group
  continuous : Continuous j
  injective : Function.Injective j
  lies_over : ∀ x, (j x).val.2 = x.val.2
  aligned : ∀ h, j (A.embedding (original R h)) = includeTarget S L (commonMatrix I h)
  a : Choice F u.H
  v : L.dual
  d : L.dual
  on_tori : ∀ N : DualModel F u.H L, Displays M N a v → OnTori q N A.model j
  normalized : ∀ w (h : (turn t d (S.projection w), w) ∈ (targetGroup S L).group),
    P.map ⟨_, h⟩ = 1
  split : ∀ (N : DualModel F u.H L) (Q : CentralDualProjection S.projection.toMonoidHom N u.i),
    P.map = Q.map → IsSplittingSection N (turn t d) → SplitMap (t := u) A Q j

private theorem extend_split (A : Lift R z) (P : CentralDualProjection S.projection.toMonoidHom M u.i)
    {s : Field.absoluteGaloisGroup F →* ComplexGL A.L.n}
    {t : Field.absoluteGaloisGroup F →* ComplexGL L.n}
    (hs : IsSplittingSection A.model s)
    (hs₁ : ∀ w (h : (s (S.projection w), w) ∈ (targetGroup S A.L).group),
      A.projection.map ⟨_, h⟩ = 1)
    (ht : IsSplittingSection M t)
    (ht₁ : ∀ w (h : (t (S.projection w), w) ∈ (targetGroup S L).group), P.map ⟨_, h⟩ = 1)
    (e : SectionMap A.L L s t) : SplitMap (t := u) A P (e.extend S.projection.toMonoidHom) := by
  refine ⟨s, t, hs, ht, fun w x hx => ?_⟩
  have he : x = ⟨(s (S.projection w), w), e.source (S.projection w)⟩ := Subtype.ext hx
  erw [he, e.extend_section S.projection.toMonoidHom w]
  exact ⟨rfl, hs₁ _ _, ht₁ _ _⟩

private theorem extend_tori (A : Lift R z) (q : u.H ⟶ z.H)
    (a : Choice F u.H) (b : Choice F z.H) (r : a.torus ⟶ b.torus)
    (hr : a.inclusion ≫ q = CommGroupScheme.groupHom r ≫ b.inclusion)
    {s : Field.absoluteGaloisGroup F →* ComplexGL A.L.n}
    {t : Field.absoluteGaloisGroup F →* ComplexGL L.n}
    (e : SectionMap A.L L s t) (v : L.dual)
    (he : ∀ x, (e.hom (torusPoint A.model b x)).val = v.val * M.embed a
      (dualPullback a b ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)
        * v.val⁻¹) (N : DualModel F u.H L) (h : Displays M N a v) :
    OnTori q N A.model (e.extend S.projection.toMonoidHom) := by
  obtain ⟨E, f, hf⟩ := h
  refine ⟨withCover a f, b, r, hr.symm, fun x hx => ?_⟩
  let y := dualPullback a b ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x
  change (e.extend S.projection.toMonoidHom
    (SectionMap.includeFibre _ A.L (torusPoint A.model b x))).val.1 = N.embed (withCover a f) y
  rw [e.extend_fibre, hf]
  exact he x

set_option maxHeartbeats 3000000 in
/-- Align the inclusion above a projection and normalize its target section. -/
theorem branch (rigid : Rigidity) (pinned : PinnedExtension)
    (A : Lift R z) (I : MatrixInclusion R u M)
    (P : CentralDualProjection S.projection.toMonoidHom M u.i)
    (hP : ∀ h, P.map (includeTarget S L (commonMatrix I h)) = 1)
    (t : Field.absoluteGaloisGroup F →* ComplexGL L.n) (ht : IsSplittingSection M t)
    (hn : ∀ w (h : (t (S.projection w), w) ∈ (targetGroup S L).group), P.map ⟨_, h⟩ = 1)
    (q : u.H ⟶ z.H) (q' : u.H ⟶ z'.H) (sq : IsPullback q q' z.p z'.p)
    (hq : q ≫ z.p = u.p) : Nonempty (Branch A I P t q) := by
  obtain ⟨s, hs, hs₁⟩ := A.projection.natural
  let a := reference R u
  obtain ⟨b, r, hr⟩ := a.exists_torusFactorization (chosenChoice F z.H z.isZExtension.source_reductive) q
  obtain ⟨i, w, hc, hi, hiT, hw⟩ := pinned (projectionExtension z z' u q q' sq)
    M A.model a b r hr s t hs ht
  obtain ⟨v, hv⟩ := align_matrix rigid A I q hq a b r hr i hc hi hiT
  obtain ⟨c, h, hch⟩ := I.generate (v * w).val (v * w).property
  let d := commonMatrix I h
  have hd : v.val * w.val = c.val * d.val := hch
  have comm (x : A.L.dual) : v.val * (i x).val * v.val⁻¹ * c.val =
      c.val * (v.val * (i x).val * v.val⁻¹) :=
    Subgroup.mem_centralizer_iff.mp c.property.2 _ (conjugate i v x).property
  let e : SectionMap A.L L s (turn t d) :=
    ⟨conjugate i v, hs.2.1, turn_mem t ht.2.1 d, fun σ x y hxy =>
      adjust (t := t σ) (x := (i x).val) (y := (i y).val) (hw σ x y hxy) hd (comm x) (comm y)⟩
  have hn' := turn_normalized P t ht hn d (hP h)
  refine ⟨⟨e.extend S.projection.toMonoidHom,
    e.continuous _ S.projection.continuous hs.1 ((continuous_const.mul ht.1).mul continuous_const)
      (conjugate_continuous hc v), e.injective _ (conjugate_injective hi v), e.over_apply _,
    ?_, a, v, d, extend_tori (M := M) A q a b r hr e v ?_, hn', ?_⟩⟩
  · intro x
    rw [A.matrix_apply, hv]
    exact e.extend_fibre _ (A.matrix x)
  · intro x
    change v.val * (i (torusPoint A.model b x)).val * v.val⁻¹ = _
    rw [hiT]
    rfl
  · intro N Q hQ hN
    rw [hQ] at hn'
    exact extend_split (u := u) A Q hs hs₁ hN hn' e

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
