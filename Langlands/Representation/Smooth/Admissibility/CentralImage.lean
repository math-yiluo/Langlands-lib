import Langlands.Representation.Smooth.Definitions
import Langlands.Representation.OrbitSpan
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Finiteness.Nakayama

/-! # The image of the central group algebra on an irreducible representation -/

noncomputable section

namespace Langlands.ZCompact

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V) (Z : Subgroup G)

/-- The image of `k[Z]` in the endomorphisms of the representation space. -/
def centralImage : Subalgebra k (Module.End k V) :=
  (Representation.asAlgebraHom (ρ.comp Z.subtype)).range

theorem mem_centralImage (z : Z) : ρ z ∈ centralImage ρ Z := by
  exact ⟨MonoidAlgebra.single z 1, by simp [Representation.asAlgebraHom_single]⟩

theorem commute_of_mem (f : Module.End k V) (hf : f ∈ centralImage ρ Z)
    (t : Module.End k V) (ht : ∀ z : Z, Commute (ρ z) t) : Commute f t := by
  obtain ⟨a, rfl⟩ := hf
  change Commute (Representation.asAlgebraHom (ρ.comp Z.subtype) a) t
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | single z c =>
    rw [Representation.asAlgebraHom_single]
    exact (ht z).smul_left c

theorem commute_action (hZ : Z ≤ Subgroup.center G) (a : centralImage ρ Z) (g : G) :
    Commute a.val (ρ g) := by
  apply commute_of_mem ρ Z _ a.prop
  intro z
  exact (show Commute g (z : G) from Subgroup.mem_center_iff.mp (hZ z.prop) g).symm.map ρ

theorem image_mul_comm (hZ : Z ≤ Subgroup.center G) (a b : centralImage ρ Z) : a * b = b * a := by
  apply Subtype.ext
  exact (commute_of_mem ρ Z _ a.prop b.val fun z => (commute_action ρ Z hZ b z).symm).eq

/-- The ordinary fixed space endowed with the action of the central image. -/
def fixed (hZ : Z ≤ Subgroup.center G) (J : Subgroup G) : Submodule (centralImage ρ Z) V where
  carrier := fixedVectors ρ J
  add_mem' := (fixedVectors ρ J).add_mem
  zero_mem' := (fixedVectors ρ J).zero_mem
  smul_mem' a x hx g := by
    change ρ g (a.val x) = a.val x
    rw [← Module.End.mul_apply, (commute_action ρ Z hZ a g).symm.eq, Module.End.mul_apply]
    exact congrArg a.val (hx g)

theorem bijective_of_ne_zero (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (a : centralImage ρ Z) (ha : a ≠ 0) : Function.Bijective a.val := by
  let f : ρ.IntertwiningMap ρ :=
    { toLinearMap := a.val
      isIntertwining' := fun g => (commute_action ρ Z hZ a g).eq }
  exact (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right fun h =>
    ha (Subtype.ext (congrArg Representation.IntertwiningMap.toLinearMap h))

/-- A nonzero fixed space finite over the central image makes that image a field. -/
theorem isField_of_fg_fixed (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (J : Subgroup G) (hfg : (fixed ρ Z hZ J).FG) {v : V} (hv : v ∈ fixedVectors ρ J)
    (hv0 : v ≠ 0) : IsField (centralImage ρ Z) := by
  let : CommRing (centralImage ρ Z) :=
    { (inferInstance : Ring (centralImage ρ Z)) with mul_comm := image_mul_comm ρ Z hZ }
  have : Nontrivial V := ⟨⟨v, 0, hv0⟩⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have hb := bijective_of_ne_zero ρ Z hi hZ a ha
  have hle : fixed ρ Z hZ J ≤ Ideal.span {a} • fixed ρ Z hZ J := by
    intro x hx
    obtain ⟨y, rfl⟩ := hb.surjective x
    have hy : y ∈ fixed ρ Z hZ J := by
      intro g
      apply hb.injective
      change a.val (ρ g y) = a.val y
      rw [← Module.End.mul_apply, (commute_action ρ Z hZ a g).eq, Module.End.mul_apply]
      exact hx g
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton a)) hy
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ hfg hle
  have hr0 : r = 0 := by
    by_contra h
    apply hv0
    apply (bijective_of_ne_zero ρ Z hi hZ r h).injective
    rw [map_zero]
    exact hr' v hv
  rw [hr0, zero_sub, Ideal.mem_span_singleton, dvd_neg] at hr
  exact hr.imp fun _ h => h.symm

/-- Zariski's lemma applied to the central image on a nonzero finite module of fixed vectors. -/
theorem finite_image_of_fg_fixed (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (ht : Algebra.FiniteType k (centralImage ρ Z)) (J : Subgroup G)
    (hfg : (fixed ρ Z hZ J).FG) {v : V} (hv : v ∈ fixedVectors ρ J)
    (hv0 : v ≠ 0) : Module.Finite k (centralImage ρ Z) := by
  let := (isField_of_fg_fixed ρ Z hi hZ J hfg hv hv0).toField
  exact finite_of_finite_type_of_isJacobsonRing k (centralImage ρ Z)

/-- A fixed space finite over a finite type central image is finite dimensional. -/
theorem finite_fixed_of_fg (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (ht : Algebra.FiniteType k (centralImage ρ Z)) (J : Subgroup G)
    (hfg : (fixed ρ Z hZ J).FG) : FiniteDimensional k (fixedVectors ρ J) := by
  by_cases h : fixedVectors ρ J = ⊥
  · rw [h]; infer_instance
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have := finite_image_of_fg_fixed ρ Z hi hZ ht J hfg hv hv0
  exact Module.Finite.iff_fg.mpr (hfg.restrictScalars (R := k))

end Langlands.ZCompact
