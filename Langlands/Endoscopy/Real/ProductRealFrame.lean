import Langlands.Endoscopy.Real.ProductRealSeed
import Langlands.Endoscopy.Real.ProductRealChamber
import Langlands.Representation.RealReductive.CartanSubgroupExponential

/-! # Type C and D root coordinates for a scalar test -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}

/-- Roots ending at coordinate `j` in increasing order. The first summand
is a singleton in type C and empty in type D. -/
abbrev RootAt {s : Shape} (j : Index s) := Fin (s.NO % 2) ⊕ (Fin j.val × Bool)

abbrev RootIndex (s : Shape) := Σ j : Index s, RootAt j

def rootValue (c : Index s → ℂ) (j : Index s) : RootAt j → ℂ
  | .inl _ => 2 * c j
  | .inr (i, true) => c j + c (i.castLE j.isLt.le)
  | .inr (i, false) => c j - c (i.castLE j.isLt.le)

theorem sum_rootValue (c : Index s → ℂ) (j : Index s) :
    ∑ r, rootValue c j r = 2 * (((j.val + s.NO % 2 : ℕ) : ℂ) * c j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hp (i : Fin j.val) : (∑ b : Bool, rootValue c j (.inr (i, b))) = 2 * c j := by
    rw [Fintype.sum_bool]
    simp only [rootValue]
    ring
  simp only [hp]
  simp only [rootValue, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Continuous torus coordinates, their logarithmic differentials and a
bijection from the type C or D list onto the actual positive roots. -/
structure Frame (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (s : Shape) where
  coord : Index s → R.cartanSubgroup 𝔥 →* ℂˣ
  continuous : ∀ j, Continuous (coord j)
  form : Index s → 𝔥 →ₗ[ℝ] ℂ
  exponential : ∀ j (Y : R.cartanZeroLieAlgebra 𝔥) (b : R.cartanSubgroup 𝔥),
    (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y →
    (coord j b : ℂ) = Complex.exp (form j (R.cartanZeroToCartan 𝔥 Y))
  index : RootIndex s ≃ ↥P
  value : ∀ (j : Index s) (r : RootAt j) (X : 𝔥),
    (index ⟨j,r⟩).val X = rootValue (fun i => form i X) j r

namespace Frame

variable (F : Frame R 𝔥 P s)

theorem rho (X : 𝔥) : R.rhoFunctional 𝔥 P X =
    ∑ j : Index s, ((j.val + s.NO % 2 : ℕ) : ℂ) * F.form j X := by
  have he : (∑ α ∈ P, α X) =
      ∑ j : Index s, ∑ r : RootAt j, rootValue (fun i => F.form i X) j r := by
    rw [← Finset.sum_coe_sort, ← Fintype.sum_sigma']
    exact Fintype.sum_equiv F.index.symm _ _ fun α => by
      obtain ⟨⟨j,r⟩,rfl⟩ := F.index.surjective α
      rw [Equiv.symm_apply_apply, F.value]
  rw [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply, Complex.real_smul, he]
  simp only [sum_rootValue, ← Finset.mul_sum]
  push_cast
  ring

variable (k : s.I → ℕ) (p : Position s) (flip : Orthogonal s → Bool)

def parameter : 𝔥 →ₗ[ℝ] ℂ := ∑ i : Orthogonal s, (k i.val / 2) •
  (if flip i then -F.form (p i) else F.form (p i))

theorem parameter_apply (X : 𝔥) : F.parameter k p flip X =
    ∑ i : Orthogonal s, ((k i.val / 2 : ℕ) : ℂ) *
      (if flip i then -F.form (p i) X else F.form (p i) X) := by
  rw [parameter, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [LinearMap.smul_apply, nsmul_eq_mul]

/-- On the identity component of the Cartan the logarithm exists, and
its coordinate values give the required plane weights and shift. -/
theorem hasWeights (hc : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra 𝔥)
    (E : EllipticSeed R 𝔥 P) (hl : E.lam = F.parameter k p flip)
    (D : RealData.{w} s) (a : D.Z →* ℂˣ) (z : D.Z →* R.cartanCentralSubgroup 𝔥)
    (hz : ∀ t, (z t).val ∈ connectedComponent (1 : R.cartanSubgroup 𝔥))
    (hs : ∀ t j, F.coord j (z t).val = a t) : E.HasWeights D a z k := by
  intro t
  obtain ⟨Y,hY⟩ := R.exists_cartanZeroExp_of_mem_connectedComponent hc hh (hz t)
  refine ⟨Y,hY,⟨⟨fun j => F.form j (R.cartanZeroToCartan 𝔥 Y), ?_, p, flip, ?_, F.rho _⟩⟩⟩
  · intro j
    rw [← F.exponential j Y (z t).val hY.symm, hs]
  · rw [hl, F.parameter_apply]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
