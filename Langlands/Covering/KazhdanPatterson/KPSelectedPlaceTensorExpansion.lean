import Langlands.Representation.NormalizedIntertwining.Archimedean.GridInterpolation

/-! # Tensor expansion of selected place data -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function Langlands.NormalizedIntertwining.Archimedean

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]

/-- The span of the slices of a joint function obtained by varying one place. -/
def kpSelectedPlaceSliceSpan (φ : (∀ i, G i) → ℂ) (i : ι) : Submodule ℂ (G i → ℂ) :=
  Submodule.span ℂ (Set.range fun y => fun x => φ (update y i x))

omit [∀ i, Group (G i)] in
theorem mem_kpSelectedPlaceSliceSpan (φ : (∀ i, G i) → ℂ) (i : ι) (y : ∀ i, G i) :
    (fun x => φ (update y i x)) ∈ kpSelectedPlaceSliceSpan φ i :=
  Submodule.subset_span (Set.mem_range_self y)

/-- The span of translates of a joint function by elements of a single place. -/
def kpSelectedPlaceRightSpan (φ : (∀ i, G i) → ℂ) (i : ι) (C : Set (G i)) :
    Submodule ℂ ((∀ i, G i) → ℂ) :=
  Submodule.span ℂ (Set.range fun k : C => fun y => φ (update y i (y i * k)))

/-- A finite span of right translates gives a finite span of the slices in that place if
finitely many representatives suffice modulo the left covariance and right translate sets. -/
theorem finiteDimensional_kpSelectedPlaceSliceSpan
    (φ : (∀ i, G i) → ℂ) (i : ι) (P C : Set (G i)) (η : P → ℂ) (R : Finset (G i))
    (hcover : ∀ x : G i, ∃ (p : P) (a : R) (k : C), x = p.val * a.val * k.val)
    (hcov : ∀ (p : P) (y : ∀ i, G i) (x : G i),
      φ (update y i (p.val * x)) = η p * φ (update y i x))
    [FiniteDimensional ℂ (kpSelectedPlaceRightSpan φ i C)] :
    FiniteDimensional ℂ (kpSelectedPlaceSliceSpan φ i) := by
  classical
  choose p a k hx using hcover
  let V := kpSelectedPlaceRightSpan φ i C
  let v (k : C) : V := ⟨_, Submodule.subset_span (Set.mem_range_self k)⟩
  let assemble : (R → Module.Dual ℂ V) →ₗ[ℂ] (G i → ℂ) :=
    { toFun := fun f x => η (p x) * f (a x) (v (k x))
      map_add' := by
        intro f g
        funext x
        exact mul_add _ _ _
      map_smul' := by
        intro c f
        funext x
        exact mul_left_comm _ _ _ }
  have hrange : kpSelectedPlaceSliceSpan φ i ≤ LinearMap.range assemble := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    refine ⟨fun a => (LinearMap.proj (update y i a.val)).comp V.subtype, ?_⟩
    funext x
    change η (p x) * φ (update (update y i (a x).val) i
      ((update y i (a x).val) i * (k x).val)) = φ (update y i x)
    rw [update_self, update_idem, ← hcov, ← mul_assoc, ← hx]
  let : FiniteDimensional ℂ (LinearMap.range assemble) := LinearMap.finiteDimensional_range _
  exact Submodule.finiteDimensional_of_le hrange

variable (G) in
/-- A covariant function on finitely many places is a finite sum of products of
elements of its local slice spans, under finite compact-translate and double coset hypotheses. -/
def KPSelectedPlaceTensorExpansionStatement [Fintype ι] : Prop :=
  ∀ (φ : (∀ i, G i) → ℂ) (P C : ∀ i, Set (G i)) (η : ∀ i, P i → ℂ)
    (R : ∀ i, Finset (G i)),
    (∀ i (x : G i), ∃ (p : P i) (a : R i) (k : C i), x = p.val * a.val * k.val) →
    (∀ i (p : P i) (y : ∀ i, G i) (x : G i),
      φ (update y i (p.val * x)) = η i p * φ (update y i x)) →
    (∀ i, FiniteDimensional ℂ (kpSelectedPlaceRightSpan φ i (C i))) →
    ∃ (s : Finset (∀ i, G i)) (e : ∀ i, G i → G i → ℂ),
      (∀ i x, e i x ∈ kpSelectedPlaceSliceSpan φ i) ∧
      ∀ y, φ y = ∑ z ∈ s, φ z * ∏ i, e i (z i) (y i)

theorem kpSelectedPlaceTensorExpansion [Fintype ι] : KPSelectedPlaceTensorExpansionStatement G := by
  intro φ P C η R hcover hcov hfinite
  let (i : ι) : FiniteDimensional ℂ (kpSelectedPlaceRightSpan φ i (C i)) := hfinite i
  let (i : ι) : FiniteDimensional ℂ (kpSelectedPlaceSliceSpan φ i) :=
    finiteDimensional_kpSelectedPlaceSliceSpan φ i (P i) (C i) (η i) (R i) (hcover i) (hcov i)
  exact exists_grid_interpolation (kpSelectedPlaceSliceSpan φ) φ
    (mem_kpSelectedPlaceSliceSpan φ)

end Langlands.KazhdanPatterson
