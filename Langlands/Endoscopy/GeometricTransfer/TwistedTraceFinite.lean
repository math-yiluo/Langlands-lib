import Langlands.Endoscopy.GeometricTransfer.TwistedTraceSeparation
import Mathlib.RingTheory.FiniteStability

/-! # Finitely many twisted traces detect equality of all twisted traces -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TwistedTrace
open SimultaneousTransfer Langlands.GroupScheme

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem finite_tests {B : Type u} [CommRing B] [Algebra F B] [Algebra.FiniteType F B]
    {Idx : Type*} (z : Idx → B) :
    ∃ (n : ℕ) (t : Fin n → Idx), ∀ x y : B →ₐ[F] F,
      (∀ i, x (z (t i)) = y (z (t i))) → ∀ j, x (z j) = y (z j) := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  have : IsNoetherianRing (B ⊗[F] B) := Algebra.FiniteType.isNoetherianRing B _
  let d (i : Idx) := z i ⊗ₜ[F] (1 : B) - (1 : B) ⊗ₜ[F] z i
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := B ⊗[F] B)
    (range d)).mp (isNoetherian_def.mp (by infer_instance) _)
  have hpre : ∀ a : s, ∃ i, d i = a.val := fun a => hs a.property
  choose t ht using hpre
  let e := Fintype.equivFin s
  refine ⟨_, fun i => t (e.symm i), ?_⟩
  intro x y hxy j
  let f : B ⊗[F] B →ₐ[F] F := Algebra.TensorProduct.lift x y fun _ _ => Commute.all _ _
  have key (i : Idx) : d i ∈ RingHom.ker f ↔ x (z i) = y (z i) := by
    rw [RingHom.mem_ker]
    simp only [d, f, map_sub, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul,
      sub_eq_zero]
  have hle : Ideal.span (range d) ≤ RingHom.ker f := by
    change Submodule.span (B ⊗[F] B) (range d) ≤ _
    rw [he, Submodule.span_le]
    intro a ha
    let b : s := ⟨a, ha⟩
    have hb := (key (t (e.symm (e b)))).mpr (hxy (e b))
    rw [Equiv.symm_apply_apply, ht] at hb
    exact hb
  exact (key j).mp (hle (Ideal.subset_span (mem_range_self _)))

/-- A list of twisted traces that tests equality of the values of all twisted traces. -/
structure Family (α : G ≅ G) where
  size : ℕ
  test : Fin size → TwistedTrace α
  determines : ∀ x y, (∀ i, (test i).value x = (test i).value y) →
    ∀ T : TwistedTrace α, T.value x = T.value y

variable (α : G ≅ G)

theorem exists_family [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] :
    Nonempty (Family α) := by
  obtain ⟨⟨B⟩, ⟨j⟩⟩ := (essImage_algSpec (G := G.X)).mpr (by infer_instance)
  have : Algebra.FiniteType F B := finiteType j
  obtain ⟨n, t, ht⟩ := finite_tests (F := F) (B := B)
    (fun T : TwistedTrace α => coordinate j T.rep T.op)
  refine ⟨n, t, fun x y h T => ?_⟩
  have h' := ht (evaluate j x) (evaluate j y)
  simp only [evaluate_coordinate] at h'
  exact h' h T

/-- The chosen finite family for the given twist. -/
def family [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] : Family α :=
  Classical.choice (exists_family α)

variable {α} (D : Family α)

def Family.value (x : rationalPoints G) (i : Fin D.size) : F := (D.test i).value x

theorem Family.eq_iff {x y : rationalPoints G} : D.value x = D.value y ↔
    ∀ T : TwistedTrace α, T.value x = T.value y :=
  ⟨fun h => D.determines x y (congrFun h), fun h => funext fun i => h (D.test i)⟩

theorem Family.eq_iff_conj [IsAlgClosed F] [CharZero F] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {x y : rationalPoints G} (hx : ClosedOrbit α x) (hy : ClosedOrbit α y) :
    D.value x = D.value y ↔ ∃ g, (rationalTwist α).conj g x = y := by
  rw [D.eq_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨T, hx', hy'⟩ := exists_separating_trace α hG hx hy hn
    exact zero_ne_one (hx'.symm.trans ((h T).trans hy'))
  · rintro ⟨g, rfl⟩ T
    exact (T.conj g x).symm

end Langlands.Endoscopy.GeometricTransfer.TwistedTrace
