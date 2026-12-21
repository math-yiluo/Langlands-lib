import Langlands.Stabilization.Geometric.Descent.Hyperspecial
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Central translations preserving boundedness outside a finite set of places -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

section Topological

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Commuting elements lying separately in compact subgroups have bounded product. -/
theorem compact_subgroup_mul {x y : A} (h : Commute x y)
    {U V : Subgroup A} (hu : IsCompact (U : Set A)) (hv : IsCompact (V : Set A))
    (hx : x ∈ U) (hy : y ∈ V) : ∃ W : Subgroup A, IsCompact (W : Set A) ∧ x * y ∈ W := by
  refine ⟨(Subgroup.zpowers (x * y)).topologicalClosure, ?_,
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
  apply (hu.mul hv).closure_of_subset
  intro a ha
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  exact ⟨_, U.zpow_mem hx n, _, V.zpow_mem hy n, (h.mul_zpow n).symm⟩

/-- A bounded central element belongs to every maximal compact subgroup. -/
theorem mem_maximalCompact_of_central {z : A} (hz : z ∈ Subgroup.center A)
    {U K : Subgroup A} (hu : IsCompact (U : Set A)) (hzu : z ∈ U)
    (hk : IsCompact (K : Set A))
    (hm : ∀ L : Subgroup A, IsCompact (L : Set A) → K ≤ L → L = K) : z ∈ K := by
  let : (Subgroup.zpowers z).Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz)
  let H := Subgroup.zpowers z ⊔ K
  have hc : IsCompact (H.topologicalClosure : Set A) := by
    apply (hu.mul hk).closure_of_subset
    intro a ha
    obtain ⟨u, hu', k, hk', rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ha
    exact ⟨u, Subgroup.zpowers_le.mpr hzu hu', k, hk', rfl⟩
  have he := hm _ hc (le_trans le_sup_right H.le_topologicalClosure)
  exact he ▸ H.le_topologicalClosure ((show Subgroup.zpowers z ≤ H from le_sup_left) (Subgroup.mem_zpowers z))

end Topological

variable {F : Type u} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G}
  {S : Finset (Place F)} {K : Levels G}

theorem localSection_map (q : G ⟶ Q) (x : rationalPoints G) (v : Place F) :
    localSection (rationalPoints.map q x) v =
      G.affinePointsTarget q (placeCompletion F v) (localSection x v) := by
  unfold localSection
  rw [← atPlace_map, rationalCoeffEquiv_map]
  apply congrArg
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality q (CommAlgCat.ofHom
    (Algebra.ofId F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F))))
    (rationalCoeffEquiv F G x)

theorem localSection_central (hi : IsCentral i) (z : rationalPoints Z.toGrp) (v : Place F) :
    localSection (rationalPoints.map i z) v ∈ Subgroup.center (PlaceGroupPoints F G v) := by
  rw [localSection_map]
  exact Subgroup.mem_center_iff.mpr fun y =>
    (commute_of_mem_center (hi _ (localSection z v)) y).eq.symm

/-- The rational central units `Z_{S,o}` for a given embedding and local levels. -/
def centralUnits (S : Finset (Place F)) (i : Z.toGrp ⟶ G) (K : Levels G) :
    Subgroup (rationalPoints Z.toGrp) where
  carrier := {z | ∀ v ∉ S, localSection (rationalPoints.map i z) v ∈ K v}
  one_mem' := by intro v _; simp [localSection]
  mul_mem' := by
    intro z w hz hw v hv
    simpa only [localSection, map_mul] using (K v).mul_mem (hz v hv) (hw v hv)
  inv_mem' := by
    intro z hz v hv
    simpa only [localSection, map_inv] using (K v).inv_mem (hz v hv)

theorem mem_centralUnits (z : rationalPoints Z.toGrp) :
    z ∈ centralUnits S i K ↔ ∀ v ∉ S, localSection (rationalPoints.map i z) v ∈ K v := Iff.rfl

theorem mem_centralUnits_iff_bounded [IsAffine G.X.left] (hi : IsCentral i)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (z : rationalPoints Z.toGrp) :
    z ∈ centralUnits S i K ↔ BoundedOutside S (rationalPoints.map i z) := by
  constructor
  · intro hz v hv
    cases v with
    | inl w => exact (hv (hS w)).elim
    | inr v => exact ⟨K (.inr v), (hK v hv).maximalCompact.1, hz _ hv⟩
  · intro hz v hv
    obtain ⟨U, hu, hzu⟩ := hz v hv
    cases v with
    | inl w => exact (hv (hS w)).elim
    | inr v =>
      obtain ⟨hk, hm⟩ := (hK v hv).maximalCompact
      exact mem_maximalCompact_of_central (localSection_central hi z (.inr v)) hu hzu hk hm

theorem BoundedOutside.conj [IsAffine G.X.left] {x y : rationalPoints G}
    (hx : BoundedOutside S x) (hc : IsConj x y) : BoundedOutside S y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  intro v hv
  obtain ⟨U, hu, hux⟩ := hx v hv
  let a := localSection g v
  refine ⟨U.map (MulAut.conj a).toMonoidHom, ?_, localSection x v, hux, ?_⟩
  · exact hu.image (show Continuous (fun b => a * b * a⁻¹) by fun_prop)
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, a, localSection, map_mul, map_inv]

theorem localSection_commute (hi : IsCentral i) (z : rationalPoints Z.toGrp) (v : Place F)
    (a : PlaceGroupPoints F G v) : Commute (localSection (rationalPoints.map i z) v) a :=
  (Subgroup.mem_center_iff.mp (localSection_central hi z v) a).symm

theorem BoundedOutside.central_mul [IsAffine G.X.left] (hi : IsCentral i)
    {x : rationalPoints G} {z : rationalPoints Z.toGrp}
    (hx : BoundedOutside S x) (hz : BoundedOutside S (rationalPoints.map i z)) :
    BoundedOutside S (rationalPoints.map i z * x) := by
  intro v hv
  obtain ⟨U, hu, hzu⟩ := hz v hv
  obtain ⟨V, hv', hxv⟩ := hx v hv
  have h := compact_subgroup_mul (localSection_commute hi z v _) hu hv' hzu hxv
  simpa only [localSection, map_mul] using h

theorem CentralQuotient.same_bounded_class_iff {q : G ⟶ Q} (h : CentralQuotient i q)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (x y : rationalPoints G) (hx : BoundedOutside S x) (hy : BoundedOutside S y) :
    IsConj (rationalPoints.map q x) (rationalPoints.map q y) ↔
      ∃ z ∈ centralUnits S i K, IsConj x (rationalPoints.map i z * y) := by
  let := h.source.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rw [h.same_class_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, (mem_centralUnits_iff_bounded h.central hS hK z).mpr ?_, hz⟩
    intro v hv
    obtain ⟨U, hu, haz⟩ := hx.conj hz v hv
    obtain ⟨V, hv', hb⟩ := hy v hv
    let a := localSection (rationalPoints.map i z) v
    let b := localSection y v
    have hc : Commute (a * b) b⁻¹ :=
      (localSection_commute h.central z v _).mul_left (Commute.refl b).inv_right
    have hab : a * b ∈ U := by simpa only [a, b, localSection, map_mul] using haz
    simpa only [mul_inv_cancel_right] using compact_subgroup_mul hc hu hv' hab (V.inv_mem hb)
  · rintro ⟨z, _, hz⟩
    exact ⟨z, hz⟩

end Langlands.Stabilization.Geometric.Descent
