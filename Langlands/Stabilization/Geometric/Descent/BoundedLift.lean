import Langlands.Stabilization.Geometric.Descent.CentralApproximation
import Langlands.Stabilization.Geometric.Descent.QuotientLevels

/-! # Bounded rational lifting through a central quotient -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
    {G Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    {S : Finset (Place F)} {K : Levels G} {s : rationalPoints G} {g : AdelicGroupPoints F G}

theorem ConjugatesOutside.boundedOutside [IsAffine G.X.left]
    (hg : ConjugatesOutside S K s g)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) : BoundedOutside S s := by
  intro v hv
  have hk : IsCompact (K v : Set (PlaceGroupPoints F G v)) := by
    cases v with
    | inl w => exact (hv (hS w)).elim
    | inr v => exact (hK v hv).maximalCompact.1
  let t := atPlace F G v g
  refine ⟨(K v).map (MulAut.conj t⁻¹).toMonoidHom, ?_, _, hg v hv, ?_⟩
  · exact hk.image (show Continuous (fun b => t⁻¹ * b * (t⁻¹)⁻¹) by fun_prop)
  · simp [t, mul_assoc]

namespace CentralQuotient

/-- Local central multipliers bringing an adelic conjugate to the prescribed levels. -/
def CorrectsOutside (i : Z.toGrp ⟶ G) (S : Finset (Place F)) (K : Levels G)
    (s : rationalPoints G) (g : AdelicGroupPoints F G)
    (z : ∀ v, PlaceGroupPoints F Z.toGrp v) : Prop :=
  ∀ v ∉ S, GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F v) (z v) *
    (atPlace F G v g * localSection s v * (atPlace F G v g)⁻¹) ∈ K v

variable (h : CentralQuotient i q)

include h in
private theorem correction_at (v : Place F) (y : PlaceGroupPoints F G v)
    (hy : G.affinePointsTarget q (placeCompletion F v) y ∈ quotientLevels q K v) :
    ∃ z : PlaceGroupPoints F Z.toGrp v,
      GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F v) z * y ∈ K v := by
  obtain ⟨k, hk, he⟩ := hy
  have hk' : G.affinePointsTarget q (placeCompletion F v) (k * y⁻¹) = 1 := by
    rw [map_mul, map_inv, he, mul_inv_cancel]
  change (k * y⁻¹) ≫ q.hom.hom = 1 at hk'
  rw [← mem_range_kernelι_iff, h.quotient.2.2.2] at hk'
  obtain ⟨z, hz⟩ := hk'
  change GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F v) z = k * y⁻¹ at hz
  exact ⟨z, by rw [hz, inv_mul_cancel_right]; exact hk⟩

include h in
theorem exists_correction (hg : g ∈ levelLifts q S K (rationalPoints.map q s))
    (hint : ∀ᶠ v in cofinite, localSection s v ∈ K v) :
    ∃ z : ∀ v, PlaceGroupPoints F Z.toGrp v,
      (∀ᶠ v in cofinite, z v = 1) ∧ CorrectsOutside i S K s g z := by
  classical
  let y := fun v => atPlace F G v g * localSection s v * (atPlace F G v g)⁻¹
  have ht := hg.2
  simp only [ConjugatesOutside, atPlace_map, localSection_map, ← map_inv, ← map_mul] at ht
  have hp (v : Place F) : ∃ z : PlaceGroupPoints F Z.toGrp v,
      (y v ∈ K v → z = 1) ∧ (v ∉ S →
      GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F v) z * y v ∈ K v) := by
    by_cases hy : y v ∈ K v
    · exact ⟨1, fun _ => rfl, fun _ => by rw [map_one, one_mul]; exact hy⟩
    by_cases hv : v ∈ S
    · exact ⟨1, fun _ => rfl, fun hn => (hn hv).elim⟩
    obtain ⟨z, hz⟩ := h.correction_at v (y v) (ht v hv)
    exact ⟨z, fun he => (hy he).elim, fun _ => hz⟩
  choose z hz using hp
  refine ⟨z, ?_, fun v => (hz v).2⟩
  filter_upwards [hg.1, hint] with v hgv hsv
  exact (hz v).1 (by simpa [y, hgv] using hsv)

variable {z : ∀ v, PlaceGroupPoints F Z.toGrp v}

include h in
theorem CorrectsOutside.translate_iff (hz : CorrectsOutside i S K s g z)
    (a : rationalPoints Z.toGrp) :
    ConjugatesOutside S K (rationalPoints.map i a * s) g ↔
      ∀ v ∉ S, localSection (rationalPoints.map i a) v *
        (GroupScheme.affinePointsTarget Z.toGrp i (placeCompletion F v) (z v))⁻¹ ∈ K v := by
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have he : localSection (rationalPoints.map i a * s) v =
      localSection (rationalPoints.map i a) v * localSection s v := by
    simp only [localSection, map_mul]
  rw [he, ← mul_assoc, (localSection_commute h.central a v _).eq.symm, mul_assoc, mul_assoc]
  constructor
  · intro ht
    simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using
      (K v).mul_mem ht ((K v).inv_mem (hz v hv))
  · intro ht
    simpa only [← mul_assoc, inv_mul_cancel_right] using (K v).mul_mem ht (hz v hv)

variable (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K)

include h hS hK in
theorem rationalOutside_iff (hg : g ∈ levelLifts q S K (rationalPoints.map q s))
    (hz : CorrectsOutside i S K s g z) :
    RationalOutside i S K z ↔ ∃ x : rationalPoints G,
      rationalPoints.map q x = rationalPoints.map q s ∧ BoundedOutside S x := by
  let := h.source.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨rationalPoints.map i a * s, ?_,
      ((hz.translate_iff h a).mpr ha).boundedOutside hS hK⟩
    have ha' : rationalPoints.map i a ∈ (rationalPoints.map q).ker := by
      rw [h.kernel]
      exact ⟨a, rfl⟩
    rw [map_mul, MonoidHom.mem_ker.mp ha', one_mul]
  · rintro ⟨x, he, hx⟩
    obtain ⟨a, rfl, _⟩ := h.same_section x s he
    refine ⟨a, (hz.translate_iff h a).mp ((h.conjugatesOutside_iff hS hK hx g).mpr ?_)⟩
    rw [he]
    exact hg.2

include h hS hK in
theorem exists_boundedLift (hc : TrivialOutsideClasses i S K)
    (hint : ∀ᶠ v in cofinite, localSection s v ∈ K v)
    (hg : g ∈ levelLifts q S K (rationalPoints.map q s)) :
    ∃ x : rationalPoints G, rationalPoints.map q x = rationalPoints.map q s ∧
      BoundedOutside S x := by
  obtain ⟨z, hfin, hz⟩ := h.exists_correction hg hint
  exact (h.rationalOutside_iff hS hK hg hz).mp (hc z hfin)

include h hS hK in
theorem exists_boundedLift_of_weight_ne_zero (hc : TrivialOutsideClasses i S K)
    (hint : ∀ s : rationalPoints G, ∀ᶠ v in cofinite, localSection s v ∈ K v)
    {x : rationalPoints Q} (hx : invariantWeight h.target S (quotientLevels q K) x ≠ 0) :
    ∃ s : rationalPoints G, rationalPoints.map q s = x ∧ BoundedOutside S s := by
  obtain ⟨s, rfl⟩ := h.surjective x
  have hq : ∀ᶠ v in cofinite, localSection (rationalPoints.map q s) v ∈ quotientLevels q K v := by
    filter_upwards [hint s] with v hv
    rw [localSection_map]
    exact Subgroup.mem_map_of_mem _ hv
  obtain ⟨_, hg⟩ := h.levelLifts_nonempty hq hx
  exact h.exists_boundedLift hS hK hc (hint s) hg

include h in
/-- The threshold for bounded lifting works simultaneously for all nonzero weights
and all hyperspecial families for which rational sections are almost everywhere integral. -/
theorem eventually_exists_boundedLift (hcl : InducedClassNumberStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ K : Levels G, HyperspecialOutside S K →
        (∀ s : rationalPoints G, ∀ᶠ v in cofinite, localSection s v ∈ K v) →
        ∀ x : rationalPoints Q, invariantWeight h.target S (quotientLevels q K) x ≠ 0 →
          ∃ s : rationalPoints G, rationalPoints.map q s = x ∧ BoundedOutside S s := by
  let := h.source.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  filter_upwards [eventually_trivialOutsideClasses hcl h.induced] with S hc
  intro hS K hK hint x hx
  exact h.exists_boundedLift_of_weight_ne_zero hS hK (hc hS G i h.central K hK) hint hx

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
