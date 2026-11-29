import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.Pullback
import Langlands.Group.GL.Blocks

/-! # The block cocycle and commutators of distinct blocks -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (inl)
open scoped BigOperators commutatorElement

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A] (B : BlockShape r)

/-- The inclusion of one factor of the standard Levi. -/
def leviBlockInclusion (i : Fin B.length) : GeneralLinear (B.size i) F →* B.Levi F :=
  MonoidHom.mulSingle (fun j : Fin B.length => GeneralLinear (B.size j) F) i

/-- Determinants of the individual blocks in their original order. -/
def blockDeterminants : B.Levi F →* (Fin B.length → Fˣ) where
  toFun m i := determinant (m i)
  map_one' := by funext i; simp
  map_mul' m m' := by funext i; simp

@[simp]
theorem blockDeterminants_apply (m : B.Levi F) (i : Fin B.length) :
    blockDeterminants B m i = determinant (m i) := rfl

theorem blockDeterminants_leviBlockInclusion (i : Fin B.length) (g : GeneralLinear (B.size i) F) :
    blockDeterminants B (leviBlockInclusion B i g) = Pi.mulSingle i (determinant g) := by
  funext j
  change determinant ((Pi.mulSingle i g : B.Levi F) j) =
    (Pi.mulSingle i (determinant g) : Fin B.length → Fˣ) j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne hj]

variable (σ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)

/-- The product of the cocycles evaluated inside each block. -/
def blockInternalCocycle : CentralTwoCocycle (B.Levi F) A where
  toFun p := ∏ i, σ i (p.1 i, p.2 i)
  cocycle g h k := by
    change (∏ i, σ i (g i * h i, k i)) * (∏ i, σ i (g i, h i)) =
      (∏ i, σ i (h i, k i)) * (∏ i, σ i (g i, h i * k i))
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (σ i).identity (g i) (h i) (k i))
  normalized := by simp

@[simp]
theorem blockInternalCocycle_apply (m m' : B.Levi F) :
    blockInternalCocycle B σ (m, m') = ∏ i, σ i (m i, m' i) := rfl

/-- The block formula with untwisted internal cocycles and the full determinant twist. -/
def blockLeviCocycle (H : Fˣ →* Fˣ →* A) (c : ℤ) : CentralTwoCocycle (B.Levi F) A :=
  (blockInternalCocycle B σ).pointwiseMul
    ((CentralTwoCocycle.ofBilinear (torusPairing H c)).pullback (blockDeterminants B))

@[simp]
theorem blockLeviCocycle_apply (H : Fˣ →* Fˣ →* A) (c : ℤ) (m m' : B.Levi F) :
    blockLeviCocycle B σ H c (m, m') =
      blockInternalCocycle B σ (m, m') *
        torusPairing H c (blockDeterminants B m) (blockDeterminants B m') := rfl

private theorem blockInternalCocycle_leviBlockInclusion (i : Fin B.length)
    (g h : GeneralLinear (B.size i) F) :
    blockInternalCocycle B σ (leviBlockInclusion B i g, leviBlockInclusion B i h) = σ i (g, h) := by
  rw [blockInternalCocycle_apply, Finset.prod_eq_single i]
  · change σ i ((Pi.mulSingle i g : B.Levi F) i, (Pi.mulSingle i h : B.Levi F) i) = _
    simp
  · intro j _ hj
    change σ j ((Pi.mulSingle i g : B.Levi F) j, (Pi.mulSingle i h : B.Levi F) j) = 1
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

private theorem blockInternalCocycle_leviBlockInclusion_ne {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) :
    blockInternalCocycle B σ (leviBlockInclusion B i g, leviBlockInclusion B j h) = 1 := by
  rw [blockInternalCocycle_apply]
  apply Finset.prod_eq_one
  intro k _
  change σ k ((Pi.mulSingle i g : B.Levi F) k, (Pi.mulSingle j h : B.Levi F) k) = 1
  by_cases hk : k = i
  · subst k
    simp [Pi.mulSingle_eq_of_ne hij]
  · simp [Pi.mulSingle_eq_of_ne hk]

private theorem torusPairing_single (H : Fˣ →* Fˣ →* A) (c : ℤ) (i : Fin B.length)
    (a b : Fˣ) :
    torusPairing H c (Pi.mulSingle i a) (Pi.mulSingle i b) = H a b ^ c := by
  rw [torusPairing_apply, Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle']
  have hp : (∏ ij ∈ (Finset.univ : Finset (Fin B.length × Fin B.length)).filter
      (fun ij => ij.1 < ij.2), H ((Pi.mulSingle i a : Fin B.length → Fˣ) ij.1)
        ((Pi.mulSingle i b : Fin B.length → Fˣ) ij.2)) = 1 := by
    apply Finset.prod_eq_one
    rintro ⟨k, l⟩ hkl
    by_cases hk : k = i
    · subst k
      have hn : l ≠ i := (Finset.mem_filter.mp hkl).2.ne.symm
      simp [Pi.mulSingle_eq_of_ne hn]
    · simp [Pi.mulSingle_eq_of_ne hk]
  rw [hp, one_mul]

/-- On one block the determinant twist is exactly the twist at that block's rank. -/
theorem blockLeviCocycle_single (H : Fˣ →* Fˣ →* A) (c : ℤ) (i : Fin B.length)
    (g h : GeneralLinear (B.size i) F) :
    blockLeviCocycle B σ H c (leviBlockInclusion B i g, leviBlockInclusion B i h) =
      (σ i).pointwiseMul (determinantTwist H c) (g, h) := by
  rw [blockLeviCocycle_apply, blockInternalCocycle_leviBlockInclusion,
    blockDeterminants_leviBlockInclusion, blockDeterminants_leviBlockInclusion,
    torusPairing_single, CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply]

/-- The commutator ratio for distinct blocks depends only on their two determinants. -/
theorem blockLeviCocycle_cross_ratio (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) :
    blockLeviCocycle B σ H c (leviBlockInclusion B i g, leviBlockInclusion B j h) /
      blockLeviCocycle B σ H c (leviBlockInclusion B j h, leviBlockInclusion B i g) =
      H (determinant g) (determinant h) ^ (2 * c + 1) := by
  simp only [blockLeviCocycle_apply, blockInternalCocycle_leviBlockInclusion_ne B σ hij,
    blockInternalCocycle_leviBlockInclusion_ne B σ hij.symm, one_mul,
    blockDeterminants_leviBlockInclusion]
  rw [← torusCommutatorPairing_apply, torusCommutatorPairing_eq H hskew,
    diagonalDeterminant_apply, diagonalDeterminant_apply,
    Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle']
  suffices (∏ k, H ((Pi.mulSingle i (determinant g) : Fin B.length → Fˣ) k)
      ((Pi.mulSingle j (determinant h) : Fin B.length → Fˣ) k)) = 1 by rw [this, div_one]
  apply Finset.prod_eq_one
  intro k _
  by_cases hk : k = i
  · subst k
    simp [Pi.mulSingle_eq_of_ne hij]
  · simp [Pi.mulSingle_eq_of_ne hk]

private theorem leviBlockInclusion_commute {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) :
    Commute (leviBlockInclusion B i g) (leviBlockInclusion B j h) := by
  show (Pi.mulSingle i g : B.Levi F) * Pi.mulSingle j h = Pi.mulSingle j h * Pi.mulSingle i g
  funext k
  by_cases hk : k = i
  · subst k
    simp [Pi.mulSingle_eq_of_ne hij]
  · simp [Pi.mulSingle_eq_of_ne hk]

theorem blockLeviCover_commutator (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F)
    (x y : (blockLeviCocycle B σ H c).Extension)
    (hx : x.right = leviBlockInclusion B i g) (hy : y.right = leviBlockInclusion B j h) :
    ⁅x, y⁆ = inl (blockLeviCocycle B σ H c) (H (determinant g) (determinant h) ^ (2 * c + 1)) := by
  have hxy : Commute x.right y.right := by
    rw [hx, hy]
    exact leviBlockInclusion_commute B hij g h
  rw [CentralTwoCocycle.commutator_of_commute _ _ _ hxy, hx, hy,
    blockLeviCocycle_cross_ratio B σ H c hskew hij]

/-- Distinct blocks commute above the determinant-power subgroup of the first block. -/
theorem blockLeviCover_commute_of_pow (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F)
    (x y : (blockLeviCocycle B σ H c).Extension)
    (hx : x.right = leviBlockInclusion B i g) (hy : y.right = leviBlockInclusion B j h)
    (e : ℕ) (hexp : ∀ a : A, a ^ e = 1) (hdet : ∃ a : Fˣ, a ^ e = determinant g) :
    Commute x y := by
  obtain ⟨a, ha⟩ := hdet
  change x * y = y * x
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [blockLeviCover_commutator B σ H c hskew hij g h x y hx hy, ← ha, map_pow,
    MonoidHom.pow_apply, hexp, one_zpow, map_one]

end Langlands.KazhdanPatterson
