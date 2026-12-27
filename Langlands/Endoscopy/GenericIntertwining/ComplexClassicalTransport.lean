import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexFullAssembly

/-! # Conjugation of complex classical parameters

Inner automorphisms preserve the parameter class. On the split even orthogonal group,
conjugation by any orthogonal matrix acts by the same conjugation on the parameter,
given the principal series reflection identity. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive

universe v w

/-- The operator `π(g)` intertwines `π` with its pullback by `Ad(g)`. -/
theorem isUnitaryEquivalent_inner {G : Type v} [Group G] [TopologicalSpace G]
    {π : HilbertRepresentation.{v, w} G} (hu : π.IsUnitary)
    (f : G →* G) (hf : Continuous f) (g : G) (he : ∀ x, f x = g * x * g⁻¹) :
    IsUnitaryEquivalent π (pullback π f hf) := by
  let e : π.Space ≃ₗᵢ[ℂ] π.Space :=
    { (π.action g).toLinearMap with
      invFun := π.action g⁻¹
      left_inv := fun x => by
        change (π.action g⁻¹ * π.action g) x = x
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun x => by
        change (π.action g * π.action g⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      norm_map' := fun x => by
        change ‖π.action g x‖ = ‖x‖
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)] }
  refine ⟨e, fun x y => ?_⟩
  change (π.action g * π.action x) y = (π.action (f x) * π.action g) y
  rw [← map_mul, ← map_mul, he, inv_mul_cancel_right]

variable {b : Family} {n m : ℕ}

theorem IsBCParameter.inner {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {φ : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsBCParameter b π φ)
    (f : points b n ℂ →* points b n ℂ) (hf : Continuous f) (g : points b n ℂ)
    (he : ∀ x, f x = g * x * g⁻¹) : IsBCParameter b (pullback π f hf) φ :=
  IsBCParameter.of_isUnitaryEquivalent (isUnitaryEquivalent_inner h.isUnitary f hf g he).symm h

theorem IsEvenParameter.inner {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ)
    (f : evenSO m true ℂ →* evenSO m true ℂ) (hf : Continuous f) (g : evenSO m true ℂ)
    (he : ∀ x, f x = g * x * g⁻¹) : IsEvenParameter m (pullback π f hf) φ :=
  IsEvenParameter.of_isUnitaryEquivalent (isUnitaryEquivalent_inner h.isUnitary f hf g he).symm h

/-- Conjugation on the special orthogonal group by a member of the full orthogonal group. -/
def orthogonalConj (a : evenO m true ℂ) : evenSO m true ℂ →* evenSO m true ℂ where
  toFun x := ⟨a.val * x.val * a.val⁻¹, conj_mem_evenSO m a.property x.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change a.val * (x.val * y.val) * a.val⁻¹ =
      (a.val * x.val * a.val⁻¹) * (a.val * y.val * a.val⁻¹)
    group)

theorem continuous_orthogonalConj (a : evenO m true ℂ) : Continuous (orthogonalConj a) :=
  continuous_induced_rng.mpr ((continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem orthogonalConj_mul (a c : evenO m true ℂ) :
    orthogonalConj (a * c) = (orthogonalConj a).comp (orthogonalConj c) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change (a.val * c.val) * x.val * (a.val * c.val)⁻¹ =
    a.val * (c.val * x.val * c.val⁻¹) * a.val⁻¹
  group

theorem orthogonalConj_epsilon : orthogonalConj (epsilon m true ℂ) = evenReflect m := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  rw [coe_evenReflect, outerReflection_eq_reflection]
  rfl

theorem pullback_eq_iterated {G : Type v} [Group G] [TopologicalSpace G]
    (π : HilbertRepresentation.{v, w} G) {f : G →* G} (hf : Continuous f)
    {k l : G →* G} (hk : Continuous k) (hl : Continuous l) (he : f = k.comp l) :
    pullback π f hf = pullback (pullback π k hk) l hl := by
  subst f
  rfl

theorem orthogonalConj_special (g x : evenSO m true ℂ) :
    orthogonalConj (specialIncl m true ℂ g) x = g * x * g⁻¹ := rfl

/-- Compatibility with all orthogonal changes of basis, including determinant `-1`. -/
theorem IsEvenParameter.orthogonal (hR : EvenReflectionStatement m)
    {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ) (a : evenO m true ℂ) :
    IsEvenParameter m (pullback π (orthogonalConj a) (continuous_orthogonalConj a))
      ((orthogonalConj a).comp φ) := by
  rcases epsilon_cover m true ℂ a with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · have hi := h.inner _ (continuous_orthogonalConj _) g (orthogonalConj_special g)
    exact hi.conjugate ⟨g.val, g.property, fun z => rfl⟩
  · have he : orthogonalConj (epsilon m true ℂ * specialIncl m true ℂ g) =
        (evenReflect m).comp (orthogonalConj (specialIncl m true ℂ g)) := by
      rw [orthogonalConj_mul, orthogonalConj_epsilon]
    rw [pullback_eq_iterated π _ (continuous_evenReflect m) (continuous_orthogonalConj _) he, he]
    have hi := (h.reflect hR).inner _ (continuous_orthogonalConj _) g (orthogonalConj_special g)
    refine hi.conjugate ⟨(evenReflect m g).val, (evenReflect m g).property, fun z => ?_⟩
    change (evenReflect m (orthogonalConj (specialIncl m true ℂ g) (φ z))).val = _
    rw [orthogonalConj_special, map_mul, map_mul, map_inv]
    rfl

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
