import Langlands.Endoscopy.Cover.Levi.BaerCoherence
import Langlands.Endoscopy.Cover.Levi.BaerCoordinatesProof
import Langlands.Endoscopy.Cover.CompactPushoutProof

/-! # Coherence of disjoint union comparisons on signed tuples -/

noncomputable section
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v a b w

open CoverDatum

namespace BaerCoherence

variable {F K : Type u} [NontriviallyNormedField F]
  [NormedField K] [NormedAlgebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  {A : CoverDatum F K T I} {B : CoverDatum F K T J} {D : CoverDatum F K T R}
  {e : (I ⊕ J) ≃ R} {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover}

private theorem tuple_eq {p q : D.FullTuple} (hs : p.1 = q.1) (ht : p.2.val.1 = q.2.val.1)
    (hx : ∀ i, p.2.val.2 i = q.2.val.2 i) : p = q :=
  Prod.ext hs (Subtype.ext (Prod.ext ht (funext hx)))

private theorem continuous_merge (c : A.BaerComparison B D e hA hB hD) : Continuous c.merge :=
  c.equiv.continuous.comp (QuotientGroup.continuous_mk (N := baerSumRelation
    (A.extension hA) (B.extension hB) (A.extension_central hA) (B.extension_central hB)))

/-- Empty coordinates have a unique value at each base point. The central sign
still distinguishes the two classes in the fibre. -/
private theorem empty_equiv [LocallyCompactSpace F] [FiniteDimensional F K] [IsGalois F K]
    (hT : IsTorus T.toGrp) (h : A.IsDoubleCover) [IsEmpty I] :
    ∃ w : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* A.DoubleCover,
      IsEmptyComparison (A := A) w := by
  let v : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* A.FullTuple := {
    toFun := fun p => (p.1, ⟨(p.2, 1), fun _ i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩)
    invFun := fun p => (p.1, p.2.val.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => tuple_eq (D := A) rfl rfl (fun i => isEmptyElim i)
    map_mul' := fun _ _ => tuple_eq (D := A) rfl rfl (fun i => isEmptyElim i)
    continuous_toFun := continuous_fst.prodMk
      ((continuous_snd.prodMk continuous_const).subtype_mk _)
    continuous_invFun := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst }
  let f := A.present.comp v.toMulEquiv.toMonoidHom
  have hf : IsOpenQuotientMap f :=
    (baerCoordinates hT A).2.1.comp v.toHomeomorph.isOpenQuotientMap
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    rintro ⟨z,t⟩ ht
    have ht' : t = 1 := (congrArg A.projection ht).trans (map_one _)
    subst t
    have hz : A.inl z = 1 := ht
    exact Prod.ext ((A.extension h).inl_injective (hz.trans (map_one A.inl).symm)) rfl
  let b := MulEquiv.ofBijective f ⟨hinj, hf.surjective⟩
  let w : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* A.DoubleCover := {
    b with
    continuous_toFun := hf.continuous
    continuous_invFun :=
      (b.toEquiv.toHomeomorphOfContinuousOpen hf.continuous hf.isOpenMap).symm.continuous }
  exact ⟨w, fun _ _ => rfl, fun _ => rfl, fun p => congrArg A.present (v.apply_symm_apply p)⟩

/-- A continuous map of these extensions over the identity fixing the signs
is a homeomorphism, since both projections are covering maps. -/
private theorem cover_equiv (h : B.IsDoubleCover) (h' : D.IsDoubleCover)
    (f : B.DoubleCover →* D.DoubleCover) (hc : Continuous f)
    (hs : ∀ z, f (B.inl z) = D.inl z) (hp : ∀ y, D.projection (f y) = B.projection y) :
    ∃ g : B.DoubleCover ≃ₜ* D.DoubleCover, ∀ y, g y = f y := by
  let b := MulEquiv.ofBijective f (coverMap_bijective (B.extension h) (D.extension h') f hs hp)
  have hcomp : IsLocalHomeomorph (D.projection ∘ f) := by
    rw [show D.projection ∘ f = B.projection from funext hp]
    exact h.2.2.2.2.2.2.isLocalHomeomorph
  have ho := (hcomp.of_comp h'.2.2.2.2.2.2.isLocalHomeomorph hc).isOpenMap
  exact ⟨{ b with continuous_toFun := hc, continuous_invFun :=
    (b.toEquiv.toHomeomorphOfContinuousOpen hc ho).symm.continuous }, fun _ => rfl⟩

private theorem swap_join {p : A.FullTuple} {q : B.FullTuple} {z : D.FullTuple}
    (h : A.Joined B D e p q z) :
    B.Joined A D ((Equiv.sumComm J I).trans e) q p z := by
  obtain ⟨hs, hp, hq, hi, hj⟩ := h
  exact ⟨hs.trans (mul_comm _ _), hq, hp, hj, hi⟩

private theorem join_unique {p : A.FullTuple} {q : B.FullTuple} {z z' : D.FullTuple}
    (h : A.Joined B D e p q z) (h' : A.Joined B D e p q z') : z = z' := by
  obtain ⟨hs, ht, _, hi, hj⟩ := h
  obtain ⟨hs', ht', _, hi', hj'⟩ := h'
  refine tuple_eq (hs.trans hs'.symm) (ht.trans ht'.symm) fun x => ?_
  obtain ⟨i | j, rfl⟩ := e.surjective x
  · exact (hi i).trans (hi' i).symm
  · exact (hj j).trans (hj' j).symm

/-- Compute a merge while keeping the original points in the pullback. This
also permits use of the resulting tuple as input to another merge. -/
private theorem merge_present (c : A.BaerComparison B D e hA hB hD)
    (p : A.FullTuple) (q : B.FullTuple) {x : A.DoubleCover} {y : B.DoubleCover}
    (hx : x = A.present p) (hy : y = B.present q) (h : A.projection x = B.projection y) :
    ∃ z : D.FullTuple, A.Joined B D e p q z ∧ c.merge ⟨(x, y), h⟩ = D.present z := by
  subst x y
  exact c.join p q h

variable [LocallyCompactSpace F] [FiniteDimensional F K] [IsGalois F K]

/-- Put the empty argument first. This works for the given merge map and
for its composite with the swap on pairs. -/
private theorem empty_first (hT : IsTorus T.toGrp) (ha : A.IsDoubleCover)
    (hb : B.IsDoubleCover) (hd : D.IsDoubleCover) [IsEmpty I]
    (m : A.Pairs B →* D.DoubleCover) (hc : Continuous m)
    (hp : ∀ x, D.projection (m x) = B.projection x.val.2)
    (hj : ∀ (p : A.FullTuple) (q : B.FullTuple) (h : p.2.val.1 = q.2.val.1),
      ∃ z : D.FullTuple, A.Joined B D e p q z ∧
        m ⟨(A.present p, B.present q), h⟩ = D.present z) :
    ∃ (w : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* A.DoubleCover)
      (g : B.DoubleCover ≃ₜ* D.DoubleCover) (hw : IsEmptyComparison (A := A) w),
      IsTupleReindex (A := B) (D := D) (fun j => e (.inr j)) g ∧
      ∀ z y, m ⟨(w (z, B.projection y), y), hw.1 _ _⟩ = D.inl z * g y := by
  obtain ⟨w, hw⟩ := empty_equiv hT ha
  have signs (a b : rootsOfUnity 2 ℂ) : m (A.pairSigns B a b) = D.inl (a * b) := by
    obtain ⟨z, hz, hm⟩ := hj (a, 1) (b, 1) rfl
    have he : z = (a * b, 1) := join_unique hz ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    exact hm.trans (congrArg D.present he)
  let s := w.toMulEquiv.toMonoidHom.comp ((MonoidHom.inr _ _).comp B.projection)
  let L := pullbackLift A.projection B.projection s (MonoidHom.id _)
    (MonoidHom.ext fun y => hw.1 1 (B.projection y))
  let f := m.comp L
  have hf : Continuous f := by
    have hs : Continuous s := w.continuous.comp
      (continuous_const.prodMk hb.2.2.2.2.2.1.isOpenQuotientMap.continuous)
    exact hc.comp ((hs.prodMk continuous_id).subtype_mk _)
  have hfs (z) : f (B.inl z) = D.inl z := by
    have he : L (B.inl z) = A.pairSigns B 1 z := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      change w (1, B.projection (B.inl z)) = A.inl 1
      rw [hb.2.2.2.2.2.1.mulExact.apply_apply_eq_one, hw.2.1]
    rw [show f (B.inl z) = m (L (B.inl z)) from rfl, he, signs, one_mul]
  have hfp (y) : D.projection (f y) = B.projection y := hp (L y)
  obtain ⟨g, hg⟩ := cover_equiv hb hd f hf hfs hfp
  refine ⟨w, g, hw, ⟨fun y => (congrArg D.projection (hg y)).trans (hfp y),
    fun z => (hg _).trans (hfs z), ?_⟩, ?_⟩
  · intro q
    let p : A.FullTuple := (1, ⟨(q.2.val.1, 1), fun _ i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩)
    obtain ⟨z, ⟨hs, _, ht, _, hj'⟩, hm⟩ := hj p q rfl
    refine ⟨z, hs.trans (one_mul _), ht, hj', (hg _).trans ?_⟩
    have he : L (B.present q) = ⟨(A.present p, B.present q), rfl⟩ :=
      Subtype.ext (Prod.ext (hw.2.2 p) rfl)
    exact (congrArg m he).trans hm
  · intro z y
    have he : (⟨(w (z, B.projection y), y), hw.1 _ _⟩ : A.Pairs B) =
        A.pairSigns B z 1 * L y := by
      apply Subtype.ext
      change (w (z, B.projection y), y) = (A.inl z * w (1, B.projection y), B.inl 1 * y)
      rw [← hw.2.1, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, map_one]
      exact Prod.ext rfl (one_mul y).symm
    rw [he, map_mul, signs, mul_one, hg]
    rfl

end BaerCoherence

open BaerCoherence

/-- Disjoint union comparisons have the split unit, are symmetric, and agree
on triples whenever the three inclusions into the final index set agree. -/
theorem baerCoherence : BaerCoherenceStatement.{u,r,s,v,a,b,w} := by
  intro F K _ _ _ _ _ _ T hT I J R _ _ _ A B D hA hB hD
  constructor
  · intro e c he
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨ha, hb, na, nb, la, lb⟩ := he
      refine ⟨⟨hb, ha, nb, na, lb, la⟩, ?_⟩
      intro c' t
      obtain ⟨p, hp⟩ := (baerCoordinates hT A).2.1.surjective t.val.1
      obtain ⟨q, hq⟩ := (baerCoordinates hT B).2.1.surjective t.val.2
      obtain ⟨z, hz, hm⟩ := merge_present c p q hp.symm hq.symm t.property
      obtain ⟨z', hz', hm'⟩ := merge_present c' q p hq.symm hp.symm t.property.symm
      exact hm'.trans ((congrArg D.present (join_unique hz' (swap_join hz))).trans hm.symm)
    · intro hI
      exact empty_first (e := e) hT hA hB hD c.merge (continuous_merge c) c.merge_snd c.join
    · intro hJ
      let flipPair : B.Pairs A →* A.Pairs B := {
        toFun := fun t => ⟨t.val.swap, t.property.symm⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
      have hf : Continuous flipPair :=
        (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
      refine empty_first (e := (Equiv.sumComm J I).trans e) hT hB hA hD (c.merge.comp flipPair)
        ((continuous_merge c).comp hf) (fun t => c.merge_fst (flipPair t)) ?_
      intro q p h
      obtain ⟨z, hz, hm⟩ := c.join p q h.symm
      exact ⟨z, swap_join hz, hm⟩
  · intro L P Q _ _ _ C AB BC hC hAB hBC i j k l ab bc left right hi hj hk x y z hxy hyz
    obtain ⟨p, hp⟩ := (baerCoordinates hT A).2.1.surjective x
    obtain ⟨q, hq⟩ := (baerCoordinates hT B).2.1.surjective y
    obtain ⟨r, hr⟩ := (baerCoordinates hT C).2.1.surjective z
    obtain ⟨s, ⟨ss, st, _, sa, sb⟩, hs⟩ := merge_present ab p q hp.symm hq.symm hxy
    obtain ⟨t, ⟨ts, _, _, tb, tc⟩, ht⟩ := merge_present bc q r hq.symm hr.symm hyz
    obtain ⟨u, ⟨us, ut, _, uab, uc⟩, hu⟩ := merge_present left s r hs hr.symm
      ((ab.merge_snd ⟨(x,y), hxy⟩).trans hyz)
    obtain ⟨v, ⟨vs, vt, _, va, vbc⟩, hv⟩ := merge_present right p t hp.symm ht
      (hxy.trans (bc.merge_fst ⟨(y,z), hyz⟩).symm)
    refine hu.trans ((congrArg D.present ?_).trans hv.symm)
    refine tuple_eq ?_ ((ut.trans st).trans vt.symm) ?_
    · rw [us, vs, ss, ts, mul_assoc]
    · intro d
      obtain ⟨a | c, rfl⟩ := k.surjective d
      · obtain ⟨x' | y', rfl⟩ := i.surjective a
        · rw [uab, sa, hi, va]
        · rw [uab, sb, hj, vbc, tb]
      · rw [uc, hk, vbc, tc]

end Langlands.Endoscopy.Cover
