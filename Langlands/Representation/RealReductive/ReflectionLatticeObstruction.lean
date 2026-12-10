import Langlands.Representation.RealReductive.HarishChandraParameter

/-! # The lattice obstruction to a real reflection -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v v'

private theorem not_coboundary_of_period
    {Λ V K : Type*} [AddCommGroup Λ] [AddCommGroup V] [Module ℝ V] [Group K]
    (j : Λ →+ V) (hj : Function.Injective j) (F : V →ₗ[ℝ] V)
    (hF : ∀ z, F (F z) = z) (s : Λ →+ Λ) (hs : ∀ k, F (j k) = -j (s k))
    (E : Multiplicative V →* K) (τ : K →* K)
    (hE : ∀ z, τ (E (Multiplicative.ofAdd z)) = E (Multiplicative.ofAdd (F z)))
    (hker : ∀ z, E (Multiplicative.ofAdd z) = 1 → ∃ k, j k = z)
    (a : Λ) (ha : s a = -a) (hnorm : ∀ k, a ≠ k - s k) (z : V) :
    E (Multiplicative.ofAdd ((1 / 2 : ℝ) • j a)) ≠
      (E (Multiplicative.ofAdd z))⁻¹ * τ (E (Multiplicative.ofAdd z)) := by
  intro h
  let b := (1 / 2 : ℝ) • j a
  have hb : F b = b := by
    change F ((1 / 2 : ℝ) • j a) = (1 / 2 : ℝ) • j a
    rw [map_smul, hs, ha, map_neg, neg_neg]
  have hdiff : E (Multiplicative.ofAdd (F z - z)) = E (Multiplicative.ofAdd b) := by
    rw [sub_eq_add_neg, add_comm]
    change E ((Multiplicative.ofAdd z)⁻¹ * Multiplicative.ofAdd (F z)) = _
    rw [map_mul, map_inv, ← hE]
    exact h.symm
  obtain ⟨k, hk⟩ := hker (b - (F z - z)) (by
    change E (Multiplicative.ofAdd b / Multiplicative.ofAdd (F z - z)) = 1
    rw [map_div, hdiff, div_self'])
  have hsum : (b - (F z - z)) + F (b - (F z - z)) = j a := by
    rw [map_sub, map_sub, hF, hb]
    have hdouble : b + b = j a := by
      change (1 / 2 : ℝ) • j a + (1 / 2 : ℝ) • j a = j a
      rw [← add_smul]
      norm_num
    rw [← hdouble]
    abel
  apply hnorm k
  apply hj
  calc
    j a = (b - (F z - z)) + F (b - (F z - z)) := hsum.symm
    _ = j (k - s k) := by rw [← hk, hs, map_sub, sub_eq_add_neg]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]

local notation "B" => ℂ ⊗[ℝ] 𝔸

private abbrev realInclusion : 𝔸 →ₐ[ℝ] B := Algebra.TensorProduct.includeRight

private abbrev conjugateUnits : Bˣ →* Bˣ :=
  Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ 𝔸)).toMonoidHom

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 G) (R' : RealReductiveGroup 𝔸 H)
  (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (α : 𝔥 →ₗ[ℝ] ℂ)

/-- Lattice data obstructing a real realization of a root reflection. The complex
subgroup contains the images of every element of the real group. The exponential
chart covers the centralizer of the Cartan in that subgroup. The cocycle of a
complex representative is the exponential of half an anti-invariant period whose
lattice class is nonzero modulo the image of `1 - s`. -/
def RealReductiveGroup.HasReflectionLatticeObstruction : Prop :=
  ∃ (L : Subgroup Bˣ) (n : Bˣ), n ∈ L ∧
    (∀ h : H, Units.map realInclusion.toMonoidHom (R'.toUnits h) ∈ L) ∧
    (∀ X : 𝔥, (n : B) * realInclusion ((X : R.lieAlgebra) : 𝔸) * (↑n⁻¹ : B) =
      realInclusion ((R.rootReflection 𝔥 α X : R.lieAlgebra) : 𝔸)) ∧
    ∃ (r : ℕ) (j : (Fin r → ℤ) →+ (Fin r → ℂ))
      (E : Multiplicative (Fin r → ℂ) →* Bˣ)
      (F : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ))
      (s : (Fin r → ℤ) →+ (Fin r → ℤ)) (a : Fin r → ℤ),
      Function.Injective j ∧ (∀ z, F (F z) = z) ∧ (∀ k, F (j k) = -j (s k)) ∧
      (∀ z, conjugateUnits (E (Multiplicative.ofAdd z)) = E (Multiplicative.ofAdd (F z))) ∧
      (∀ z, E (Multiplicative.ofAdd z) = 1 ↔ ∃ k, j k = z) ∧
      (∀ t : Bˣ, (t ∈ L ∧ ∀ X : 𝔥,
        (t : B) * realInclusion ((X : R.lieAlgebra) : 𝔸) =
          realInclusion ((X : R.lieAlgebra) : 𝔸) * (t : B)) ↔
        ∃ z, E (Multiplicative.ofAdd z) = t) ∧
      s a = -a ∧ (∀ k, a ≠ k - s k) ∧
      n⁻¹ * conjugateUnits n = E (Multiplicative.ofAdd ((1 / 2 : ℝ) • j a))

/-- A real representative would make the complex representative's cocycle a
coboundary in the Cartan centralizer, contradicting the lattice obstruction. -/
theorem RealReductiveGroup.not_isRealizedReflection_of_hasReflectionLatticeObstruction
    (hd : R.HasReflectionLatticeObstruction R' 𝔥 α) : ¬ R.IsRealizedReflection R' 𝔥 α := by
  obtain ⟨L, n, hnL, hL, hn, r, j, E, F, s, a, hj, hF, hs, hE, hker, hcentralizer,
    ha, hnorm, hcocycle⟩ := hd
  rintro ⟨h, hh⟩
  let u := Units.map realInclusion.toMonoidHom (R'.toUnits h)
  have hu : conjugateUnits u = u := by
    apply Units.ext
    change (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ 𝔸))
      (realInclusion (R'.toUnits h : 𝔸)) = realInclusion (R'.toUnits h : 𝔸)
    simp [Algebra.TensorProduct.includeRight_apply]
  let t := u⁻¹ * n
  have ht (X : 𝔥) : (t : B) * realInclusion ((X : R.lieAlgebra) : 𝔸) =
      realInclusion ((X : R.lieAlgebra) : 𝔸) * (t : B) := by
    let x := realInclusion ((X : R.lieAlgebra) : 𝔸)
    have huX : (u : B) * x * (↑u⁻¹ : B) = (n : B) * x * (↑n⁻¹ : B) := by
      rw [hn X]
      change realInclusion (↑(R'.toUnits h) : 𝔸) * x * realInclusion (↑(R'.toUnits h)⁻¹ : 𝔸) = _
      simpa only [x, map_mul] using congrArg (realInclusion : 𝔸 → B) (hh X)
    change (↑u⁻¹ : B) * (n : B) * x = x * ((↑u⁻¹ : B) * (n : B))
    calc
      _ = (↑u⁻¹ : B) * ((n : B) * x * (↑n⁻¹ : B) * (n : B)) := by
        simp only [mul_assoc, Units.inv_mul, mul_one]
      _ = (↑u⁻¹ : B) * ((u : B) * x * (↑u⁻¹ : B) * (n : B)) := by rw [← huX]
      _ = _ := by
        simp only [mul_assoc, ← mul_assoc (↑u⁻¹ : B) (u : B), Units.inv_mul, one_mul]
  obtain ⟨z, hz⟩ := (hcentralizer t).mp ⟨L.mul_mem (L.inv_mem (hL h)) hnL, ht⟩
  have htCocycle : t⁻¹ * conjugateUnits t = n⁻¹ * conjugateUnits n := by
    simp [t, map_mul, map_inv, hu, mul_assoc]
  apply not_coboundary_of_period j hj F hF s hs E conjugateUnits hE
    (fun z hz => (hker z).mp hz) a ha hnorm z
  rw [hz, htCocycle, hcocycle]

end Langlands.RealReductive
