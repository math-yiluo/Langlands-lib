import Langlands.Endoscopy.Weighted.WeightHull
import Langlands.LinearAlgebra.GMFamiliesFaces
import Langlands.LinearAlgebra.GMFamilyFaceRestriction
import Langlands.LinearAlgebra.GMFamilyRootWalls
import Langlands.LinearAlgebra.GMFamilyDescentVolume
import Langlands.LinearAlgebra.GMFamilyChamberFaces
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # Weights of a centralizer below a twisted Levi space -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily
open scoped RealInnerProductSpace
open Classical

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive orthogonal set is maximal, in the direction of a point `h` of `a`, at every
chamber whose positive roots contain those positive at `h`. -/
theorem inner_le_of_posSet_subset {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {S' : Finset E} (hS' : S' ∈ parabolics R a) {h : E} (hh : h ∈ a)
    (hsub : posSet R h ⊆ S') :
    ∀ S ∈ parabolics R a, ⟪h, (Y S : E)⟫ ≤ ⟪h, (Y S' : E)⟫ := by
  obtain ⟨s', hs', hS'eq⟩ := (Finset.mem_filter.mp hS').2
  intro S hS
  induction hn : (S \ S').card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hSS : S = S'
  · rw [hSS]
  have hex : ∃ v ∈ simpleRoots a S, ⟪(v : E), s'⟫ < 0 := by
    by_contra hneg
    push Not at hneg
    have hsub' := posSet_subset_of_simpleRoots_nonneg hR hS ⟨s', hs'.1⟩
      (fun i => by simpa [real_inner_comm] using hneg i i.2)
    exact hSS (parabolic_eq_of_subset hR hS' (parabolics_subset_faces R a hS)
      (hS'eq ▸ hsub')).symm
  obtain ⟨v, hv, hvneg⟩ := hex
  obtain ⟨S'', hS'', hadj⟩ := exists_adjacentAlong hR ha hS hv
  obtain ⟨r, hr, hYr⟩ := hY S hS S'' hS'' v hadj
  obtain ⟨α, hαS, hαv⟩ := exists_root_of_mem_simpleRoots (a := a) (P := S) ⟨v, hv⟩
  have hSR : S ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hS'R : S' ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
  obtain ⟨s'', hs'', hS''eq⟩ := (Finset.mem_filter.mp hS'').2
  have hαv' : restrictedRoot a α = v := hαv
  have hinner (x : E) (hx : x ∈ a) : ⟪(v : E), x⟫ = ⟪α, x⟫ := by
    rw [← hαv']
    exact inner_restrictedRoot hx
  have hvs'' : ⟪(v : E), s''⟫ < 0 := by
    have hpos := simpleRoot_pos (R := R) (h := ⟨s'', hs''.1⟩) (v := -v) (hS''eq ▸ hadj.2.1)
    rw [Submodule.coe_inner] at hpos
    simp only [Submodule.coe_neg, inner_neg_left] at hpos
    linarith
  have hαS' : α ∉ S' := by
    intro hα
    rw [hS'eq] at hα
    have := (Finset.mem_filter.mp hα).2
    rw [← hinner s' hs'.1] at this
    linarith
  have hαh : ⟪α, h⟫ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hαS' (hsub (Finset.mem_filter.mpr ⟨hSR hαS, hpos⟩))
  have hsubset : S'' \ S' ⊂ S \ S' := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨α, Finset.mem_sdiff.mpr ⟨hαS, hαS'⟩, ?_⟩
    · intro β hβ
      obtain ⟨hβS'', hβS'⟩ := Finset.mem_sdiff.mp hβ
      refine Finset.mem_sdiff.mpr ⟨?_, hβS'⟩
      have hβR : β ∈ R := by
        rw [hS''eq] at hβS''
        exact (Finset.mem_filter.mp hβS'').1
      by_cases ht : ∃ t : ℝ, restrictedRoot a β = t • v
      · exfalso
        obtain ⟨t, ht⟩ := ht
        have hβin (x : E) (hx : x ∈ a) : ⟪β, x⟫ = t * ⟪(v : E), x⟫ := by
          rw [← inner_restrictedRoot hx, ht, Submodule.coe_smul, real_inner_smul_left]
        have h1 : 0 < ⟪β, s''⟫ := by
          rw [hS''eq] at hβS''
          exact (Finset.mem_filter.mp hβS'').2
        rw [hβin s'' hs''.1] at h1
        have ht0 : t < 0 := by
          by_contra ht0
          push Not at ht0
          nlinarith
        apply hβS'
        rw [hS'eq]
        refine Finset.mem_filter.mpr ⟨hβR, ?_⟩
        rw [hβin s' hs'.1]
        nlinarith
      · push Not at ht
        exact (hadj.2.2 β hβR ht).mpr hβS''
    · intro hα
      have h1 := (Finset.mem_sdiff.mp hα).1
      rw [hS''eq] at h1
      have h2 := (Finset.mem_filter.mp h1).2
      rw [← hinner s'' hs''.1] at h2
      linarith
  have hlt : (S'' \ S').card < n := hn ▸ Finset.card_lt_card hsubset
  have hstep := ih _ hlt S'' hS'' rfl
  have hYS : (Y S : E) = (Y S'' : E) + r • (v : E) := by
    have h1 : Y S = Y S'' + r • v := by rw [← hYr, add_sub_cancel]
    rw [h1, Submodule.coe_add, Submodule.coe_smul]
  have hvh : ⟪h, (v : E)⟫ = ⟪α, h⟫ := by rw [real_inner_comm, hinner h hh]
  rw [hYS, inner_add_right, real_inner_smul_right, hvh]
  nlinarith

/-- Every point of `a` lies in the closure of a chamber of `a`. -/
theorem exists_parabolic_posSet_subset {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    {p : E} (hp : p ∈ a) : ∃ S ∈ parabolics R a, posSet R p ⊆ S := by
  obtain ⟨q, hq⟩ := exists_regular (leviRoots R (posSet R p)) a
  have hS : posSet (leviRoots R (posSet R p)) q ∈ parabolics (leviRoots R (posSet R p)) a :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), q, hq, rfl⟩
  exact ⟨_, (chamber_union_relative hR hp hS).1, Finset.subset_union_left⟩

/-- The positive roots at a regular point form a chamber. -/
theorem posSet_mem_parabolics {R : Finset E} {a : Submodule ℝ E} {h : E}
    (hh : IsRegular R a h) : posSet R h ∈ parabolics R a :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), h, hh, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The common kernel of all roots lies in every Levi space. -/
theorem centralSpace_le_of_isLeviSpace {R : Finset E} {b : Submodule ℝ E}
    (hb : IsLeviSpace R b) : centralSpace R ≤ b := by
  obtain ⟨h₀, rfl⟩ := hb
  intro x hx
  simp only [centralSpace, leviSpaceOf, Submodule.mem_iInf] at hx ⊢
  intro α hα
  exact hx α (Finset.mem_filter.mp hα).1

omit [FiniteDimensional ℝ E] in
theorem inner_eq_zero_of_mem_centralSpace {R : Finset E} {α y : E} (hα : α ∈ R)
    (hy : y ∈ centralSpace R) : ⟪α, y⟫ = 0 := by
  simp only [centralSpace, Submodule.mem_iInf] at hy
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hy α hα)

/-- The regular points of a Levi space are dense in its relative space. -/
theorem dense_regular_relativeSpace {R : Finset E} {b : Submodule ℝ E} (hb : IsLeviSpace R b) :
    Dense {w : relativeSpace R b | ∀ α ∈ R, restrictedRoot b α ≠ 0 → ⟪α, (w : E)⟫ ≠ 0} := by
  have hcb : centralSpace R ≤ b := centralSpace_le_of_isLeviSpace hb
  have key := dense_nonzero_forms (V := relativeSpace R b)
    (R.filter fun α => restrictedRoot b α ≠ 0)
    (fun α => (innerSL ℝ α).comp (relativeSpace R b).subtypeL) ?_
  · convert key using 1
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Submodule.subtypeL_apply, and_imp]
  · intro α hα h0
    obtain ⟨hαR, hα0⟩ := Finset.mem_filter.mp hα
    have hβV : ((restrictedRoot b α : b) : E) ∈ relativeSpace R b := by
      refine Submodule.mem_inf.mpr ⟨(restrictedRoot b α).2, ?_⟩
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm, inner_restrictedRoot (hcb hy)]
      exact inner_eq_zero_of_mem_centralSpace hαR hy
    have h1 := congrArg (fun f => f ⟨_, hβV⟩) h0
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
      zero_apply] at h1
    rw [← inner_restrictedRoot (restrictedRoot b α).2, inner_self_eq_zero] at h1
    exact hα0 (Subtype.ext h1)

/-- The twisted heights lie under the centralizer heights: at a regular point `h` of the twisted
Levi space `b`, every chamber of `a` whose positive roots contain those positive at `h` has the
twisted height of the chamber of `h` as orthogonal projection to `b`. -/
def HeightsUnder (R' R : Finset E) (b a : Submodule ℝ E) (H' : Finset E → b)
    (H : Finset E → a) : Prop :=
  ∀ h : E, IsRegular R' b h → ∀ S ∈ parabolics R a, posSet R h ⊆ S →
    (H' (posSet R' h) : E) = b.starProjection (H S : E)

/-- Projected to the relative space of the twisted Levi space, the negative twisted heights and
the negative centralizer heights have the same convex hull. -/
theorem convexHull_projected_eq_of_heightsUnder {R' R : Finset E} {b a : Submodule ℝ E}
    (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hba : b ≤ a)
    {H' : Finset E → b} {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H))
    (hunder : HeightsUnder R' R b a H' H) :
    convexHull ℝ (Set.range fun P : parabolics R' b =>
        (relativeSpace R' b).orthogonalProjectionOnto ((-H' P.val : b) : E)) =
      convexHull ℝ (Set.range fun S : parabolics R a =>
        (relativeSpace R' b).orthogonalProjectionOnto ((-H S.val : a) : E)) := by
  set V := relativeSpace R' b with hV
  have hVb : V ≤ b := inf_le_left
  have hpt : ∀ h, IsRegular R' b h → ∀ S ∈ parabolics R a, posSet R h ⊆ S →
      V.orthogonalProjectionOnto ((-H' (posSet R' h) : b) : E) =
        V.orthogonalProjectionOnto ((-H S : a) : E) := by
    intro h hh S hS hsub
    rw [Submodule.coe_neg, hunder h hh S hS hsub, ← map_neg,
      Submodule.orthogonalProjectionOnto_starProjection_of_le hVb, Submodule.coe_neg]
  apply le_antisymm
  · apply convexHull_mono
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.mp hP).2
    obtain ⟨S, hS, hsub⟩ := exists_parabolic_posSet_subset hR (hba hh.1)
    exact ⟨⟨S, hS⟩, (hpt h hh S hS hsub).symm⟩
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    by_contra hnot
    have hCc : IsClosed (convexHull ℝ (Set.range fun P : parabolics R' b =>
        V.orthogonalProjectionOnto ((-H' P.val : b) : E))) :=
      (Set.finite_range _).isClosed_convexHull ℝ
    obtain ⟨f, c, hfC, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hCc hnot
    let U : Set V := {w | ∀ P : parabolics R' b,
      ⟪w, V.orthogonalProjectionOnto ((-H' P.val : b) : E)⟫ <
        ⟪w, V.orthogonalProjectionOnto ((-H S : a) : E)⟫}
    have hUo : IsOpen U := by
      simp only [U, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun P => isOpen_lt (by fun_prop) (by fun_prop)
    have hw₀ : (InnerProductSpace.toDual ℝ V).symm f ∈ U := by
      intro P
      rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      exact (hfC _ (subset_convexHull ℝ _ ⟨P, rfl⟩)).trans hfx
    obtain ⟨w, hwD, hwU⟩ := (dense_regular_relativeSpace hb).exists_mem_open hUo ⟨_, hw₀⟩
    have hreg : IsRegular R' b (w : E) := ⟨hVb w.2, hwD⟩
    obtain ⟨S', hS', hsub⟩ := exists_parabolic_posSet_subset hR (hba (hVb w.2))
    have hle := inner_le_of_posSet_subset hR ha hH hS' (hba (hVb w.2)) hsub S hS
    have hlt := hwU ⟨posSet R' (w : E), posSet_mem_parabolics hreg⟩
    rw [hpt _ hreg S' hS' hsub] at hlt
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w] at hlt
    simp only [Pi.neg_apply] at hle
    linarith

/-- The Euclidean volume of the projected hull depends only on the projected hull. -/
theorem projectedWeight_congr {V : Submodule ℝ E} {I J : Type*} [Finite I] [Finite J]
    {Y : I → E} {Z : J → E}
    (h : convexHull ℝ (Set.range fun i => V.orthogonalProjectionOnto (Y i)) =
      convexHull ℝ (Set.range fun j => V.orthogonalProjectionOnto (Z j))) :
    projectedWeight V Y = projectedWeight V Z := by
  simp only [projectedWeight, arthurWeight]
  rw [h]

/-- **Restriction of the twisted weight.** If the twisted heights lie under the centralizer
heights, the twisted weight is the volume of the projection of the hull of the negative
centralizer heights to the relative space of the twisted Levi space. -/
theorem twistedWeight_eq_projectedWeight_of_heightsUnder (hW : WeightHullStatement.{u})
    {R' R : Finset E} {b a : Submodule ℝ E} (hR' : IsRootSet R') (hb : IsLeviSpace R' b)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hba : b ≤ a)
    {H' : Finset E → b} {H : Finset E → a}
    (hH' : IsPositiveOrthogonalSet R' b (-H')) (hH : IsPositiveOrthogonalSet R a (-H))
    (hunder : HeightsUnder R' R b a H' H) :
    twistedWeight R' b H' =
      (projectedWeight (relativeSpace R' b)
        (fun S : parabolics R a => (↑(-H S.val) : E)) : ℂ) := by
  rw [hW R' b hR' hb H' hH']
  congr 1
  exact projectedWeight_congr (convexHull_projected_eq_of_heightsUnder hb hR ha hba hH hunder)

/-- The Euclidean volume of the projected hull depends only on the set of points. -/
theorem projectedWeight_congr_range {V : Submodule ℝ E} {I J : Type*} [Finite I] [Finite J]
    {Y : I → E} {Z : J → E} (h : Set.range Y = Set.range Z) :
    projectedWeight V Y = projectedWeight V Z := by
  apply projectedWeight_congr
  rw [show (fun i => V.orthogonalProjectionOnto (Y i)) = V.orthogonalProjectionOnto ∘ Y from rfl,
    show (fun j => V.orthogonalProjectionOnto (Z j)) = V.orthogonalProjectionOnto ∘ Z from rfl,
    Set.range_comp, Set.range_comp, h]

omit [FiniteDimensional ℝ E] in
/-- The common kernel of all roots lies in the space of every face. -/
theorem centralSpace_le_faceSpace {R : Finset E} {a : Submodule ℝ E} (ha : IsLeviSpace R a)
    (Q : Finset E) : centralSpace R ≤ faceSpace R a Q := by
  intro x hx
  refine Submodule.mem_inf.mpr ⟨centralSpace_le_of_isLeviSpace ha hx, ?_⟩
  simp only [centralSpace, Submodule.mem_iInf] at hx ⊢
  intro α hα
  exact hx α (Finset.mem_filter.mp hα).1

omit [FiniteDimensional ℝ E] in
/-- The space of a face is the common kernel of the roots of its Levi component. -/
theorem faceSpace_eq_centralSpace {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Q : Finset E} (hQ : Q ∈ faces R a) :
    faceSpace R a Q = centralSpace (leviRoots R Q) :=
  inf_eq_right.mpr (centralSpace_le_of_isLeviSpace (isLeviSpace_leviRoots_of_mem_faces hR ha hQ))

/-- **Face identity.** The projected weight, in `a ⊓ 𝔞_Qᗮ`, of the chambers of `a` containing a
face `Q` is the projected weight, in the relative space of the Levi roots of `Q`, of the chambers
of the Levi component. -/
theorem faceWeight_eq_projectedWeight {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Q : Finset E} (hQ : Q ∈ faces R a) (Y : Finset E → a) :
    projectedWeight (a ⊓ (faceSpace R a Q)ᗮ)
        (fun S : {S : parabolics R a // Q ⊆ S.val} => (Y S.val.val : E)) =
      projectedWeight (relativeSpace (leviRoots R Q) a)
        (fun S : parabolics (leviRoots R Q) a => (Y (Q ∪ S.val) : E)) := by
  rw [faceSpace_eq_centralSpace hR ha hQ]
  apply projectedWeight_congr_range
  ext x
  constructor
  · rintro ⟨⟨⟨S, hS⟩, hQS⟩, rfl⟩
    refine ⟨⟨S ∩ leviRoots R Q, inter_leviRoots_mem_parabolics hS⟩, ?_⟩
    have hp : ∃ p, S = posSet R p := by
      obtain ⟨p, -, hp⟩ := (Finset.mem_filter.mp hS).2
      exact ⟨p, hp⟩
    simp only [union_inter_leviRoots_of_subset hp hQS]
  · rintro ⟨⟨S, hS⟩, rfl⟩
    exact ⟨⟨⟨Q ∪ S, union_mem_parabolics hR hQ hS⟩, Finset.subset_union_left⟩, rfl⟩

/-- A positive orthogonal set restricts to the chambers of the Levi component of a face. -/
theorem isPositiveOrthogonalSet_face {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    {Q : Finset E} (hQ : Q ∈ faces R a) {Y : Finset E → a}
    (hY : IsPositiveOrthogonalSet R a Y) :
    IsPositiveOrthogonalSet (leviRoots R Q) a (fun S => Y (Q ∪ S)) := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  intro S hS S' hS' v hadj
  exact hY _ (union_mem_parabolics hR hQ hS) _ (union_mem_parabolics hR hQ hS') v
    (isAdjacentAlong_face_union hR ⟨q, hq⟩ hS hS' hadj)

/-- The face identity for weights of heights: the projected weight of the negative heights of
the chambers containing `Q` is the weight of the Levi component of `Q` at the restricted
heights. -/
theorem faceWeight_eq_twistedWeight (hW : WeightHullStatement.{u}) {R : Finset E}
    {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a) {Q : Finset E}
    (hQ : Q ∈ faces R a) {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H)) :
    (projectedWeight (a ⊓ (faceSpace R a Q)ᗮ)
        (fun S : {S : parabolics R a // Q ⊆ S.val} => ((-H) S.val.val : E)) : ℂ) =
      twistedWeight (leviRoots R Q) a (fun S => H (Q ∪ S)) := by
  rw [hW (leviRoots R Q) a (isRootSet_leviRoots hR hQ) (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)
    (fun S => H (Q ∪ S)) (isPositiveOrthogonalSet_face hR hQ hH),
    faceWeight_eq_projectedWeight hR ha hQ]
  rfl

end Langlands.Endoscopy.Weighted
