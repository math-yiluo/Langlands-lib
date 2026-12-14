import Langlands.Shimura.PEL.HarrisKottwitzCompactNorm
import Langlands.Shimura.Unitary.Involution

/-! # A commutative order of self-adjoint operators -/

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (O : Subalgebra R A) (σ : AlgebraInvolution R A) (s : A)

/-- The self-adjoint part of the integral double centralizer of a single element. -/
def symmetricOrder : Subalgebra R A where
  carrier := {x | x ∈ O ∧ σ x = x ∧ ∀ b, Commute s b → Commute x b}
  mul_mem' := by
    rintro x y ⟨hx,ex,cx⟩ ⟨hy,ey,cy⟩
    refine ⟨O.mul_mem hx hy, ?_, fun b h => (cx b h).mul_left (cy b h)⟩
    rw [σ.apply_mul, ex, ey, (cx y (cy s (.refl s)).symm).eq]
  add_mem' := by
    rintro x y ⟨hx,ex,cx⟩ ⟨hy,ey,cy⟩
    exact ⟨O.add_mem hx hy, by rw [σ.apply_add, ex, ey], fun b h => (cx b h).add_left (cy b h)⟩
  algebraMap_mem' := fun r => ⟨O.algebraMap_mem r, σ.apply_algebraMap r,
    fun b _ => Algebra.commutes r b⟩

variable {O σ s}

theorem symmetricOrder_mem (x : symmetricOrder O σ s) : (x : A) ∈ O := x.prop.1

theorem symmetricOrder_fixed (x : symmetricOrder O σ s) : σ (x : A) = x := x.prop.2.1

theorem symmetricOrder_commute (x y : symmetricOrder O σ s) : Commute (x : A) (y : A) :=
  x.prop.2.2 _ (y.prop.2.2 _ (.refl s)).symm

instance symmetricOrder_commRing : CommRing (symmetricOrder O σ s) where
  mul_comm x y := Subtype.ext (symmetricOrder_commute x y).eq

instance symmetricOrder_finite [IsNoetherianRing R] [Module.Finite R O] :
    Module.Finite R (symmetricOrder O σ s) := by
  have h : (symmetricOrder O σ s).toSubmodule ≤ O.toSubmodule := fun _ hx => hx.1
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem symmetricOrder_unit (x : symmetricOrder O σ s) (u : Aˣ) (hu : (u : A) = x)
    (hui : (↑u⁻¹ : A) ∈ O) : IsUnit x := by
  have e : σ.units u = u := Units.ext (by rw [σ.units_val, hu, symmetricOrder_fixed])
  have ei : σ (↑u⁻¹ : A) = (↑u⁻¹ : A) := by rw [← σ.units_val, σ.units_inv, e]
  let y : symmetricOrder O σ s := ⟨↑u⁻¹, hui, ei, fun b h =>
    Commute.units_inv_left (by rw [hu]; exact x.prop.2.2 b h)⟩
  refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
  apply Subtype.ext
  change (x : A) * (↑u⁻¹ : A) = 1
  rw [← hu, u.mul_inv]

/-- Correct a self-adjoint unit using self-adjoint integral coefficients which
commute with each other and with the given unit. -/
theorem symmetricOrder_norm [IsNoetherianRing R] [IsLocalRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R] [Module.Finite R O]
    (σ : AlgebraInvolution R A) (u : Aˣ) (hu : σ (u : A) = u)
    (ho : (u : A) ∈ O) (hoi : (↑u⁻¹ : A) ∈ O)
    (d : A) (hd : d ∈ O) (hdσ : σ d = d) (hc : ∀ b, Commute d b)
    (v : Aˣ) (hv : (v : A) = 4 * d - 1) (hvi : (↑v⁻¹ : A) ∈ O) :
    ∃ x y : symmetricOrder O σ (u : A),
      (u : A) * ((x : A) ^ 2 + (x : A) * y + d * (y : A) ^ 2) = 1 := by
  let S := symmetricOrder O σ (u : A)
  let a : S := ⟨u, ho, hu, fun _ h => h⟩
  let b : S := ⟨d, hd, hdσ, fun z _ => hc z⟩
  have e : (v : A) = (↑(4 * b - 1) : A) := by
    change (v : A) = S.val (4 * b - 1)
    rw [map_sub, map_mul, map_one, map_ofNat]
    exact hv
  obtain ⟨x,y,h⟩ := quadraticNorm_finiteAlgebra R a b (symmetricOrder_unit a u rfl hoi)
    (symmetricOrder_unit (4 * b - 1) v e hvi)
  refine ⟨x,y,?_⟩
  simpa only [quadraticNorm, map_add, map_mul, map_one, map_pow] using! congrArg S.val h

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
