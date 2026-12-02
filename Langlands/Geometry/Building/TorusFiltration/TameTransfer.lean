import Mathlib.Algebra.Module.LinearMap.Basic

/-! The abelian-group calculation for transfer of the induced-torus depth comparison. -/

namespace Langlands.KPTorusTransfer

variable {R A B C D : Type*} [CommRing R]
  [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

variable (i : A →+ B) (j : B →+ A) (ι : C →ₗ[R] D) (π : D →ₗ[R] C)
  (e : B ≃+ D) (u : Rˣ)

/-- Apply the induced comparison, then transfer back and divide by the degree. -/
def transfer : A →+ C where
  toFun x := (↑u⁻¹ : R) • π (e (i x))
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

variable {n : ℕ} (hu : (u : R) = n)
  (hij : ∀ x, j (i x) = n • x)
  (hιπ : ∀ y, π (ι y) = n • y)
  (he : ∀ z, e (i (j z)) = ι (π (e z)))

include hu hij he in
theorem transfer_square (x : A) :
    ι (transfer i π e u x) = e (i x) := by
  change ι ((↑u⁻¹ : R) • π (e (i x))) = e (i x)
  rw [map_smul, ← he, hij, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul R, ← hu]
  simp [smul_smul]

include hu hιπ in
theorem linear_inclusion_injective : Function.Injective ι := by
  intro x y h
  have h' := congrArg π h
  rw [hιπ, hιπ, ← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R, ← hu] at h'
  simpa [smul_smul] using congrArg (fun z : C => (↑u⁻¹ : R) • z) h'

include hu hij hιπ he in
theorem transfer_bijective (hcancel : Function.Injective (fun x : A => n • x)) :
    Function.Bijective (transfer i π e u) := by
  have square := transfer_square i j ι π e u hu hij he
  constructor
  · intro x y h
    apply hcancel
    change n • x = n • y
    rw [← hij x, ← hij y]
    apply congrArg j
    apply e.injective
    rw [← square, ← square, h]
  · intro y
    refine ⟨j (e.symm (ι ((↑u⁻¹ : R) • y))), ?_⟩
    apply linear_inclusion_injective ι π u hu hιπ
    rw [square, he, e.apply_symm_apply, hιπ, ← Nat.cast_smul_eq_nsmul R, ← hu]
    simp [smul_smul]

variable {B' D' : Type*} [AddCommGroup B'] [AddCommGroup D'] [Module R D']

include hu hij in
/-- If the map from the induced source to an induced target commutes
with their comparisons, the transferred map has the same square. -/
theorem transfer_map (f : A →+ B') (g : C →ₗ[R] D') (e' : B' ≃+ D')
    (h : ∀ z, e' (f (j z)) = g (π (e z))) (x : A) :
    g (transfer i π e u x) = e' (f x) := by
  change g ((↑u⁻¹ : R) • π (e (i x))) = _
  rw [map_smul, ← h, hij, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul R, ← hu]
  simp [smul_smul]

end Langlands.KPTorusTransfer
