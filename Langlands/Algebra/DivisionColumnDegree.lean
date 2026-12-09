import Langlands.Algebra.DivisionLatticeChains
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # The degree of an invertible matrix over a local division algebra

Let `K` be a nonarchimedean local field, `D` a central division algebra of reduced degree `d`
over `K`, and `m` a positive integer. For a matrix `g` over `D`, `colDet g ∈ K` is the
`K`-linear determinant of the left multiplication `v ↦ g v` on the column space `D^m`. It is
multiplicative and takes the diagonal matrix `diag(x_a)` to `∏ N_{D/K}(x_a)`.

For an invertible `g` the integer `colOrd g = ord_K (colDet g)` is additive. Since
`ord_K (N_{D/K} x) = d · ordD x`, the diagonal matrix `δ_s` has `colOrd δ_s = d s`; a matrix
preserving the standard lattice `Λ_0 = 𝒪_D^m` has `colOrd = 0`, because the determinant is
computed in a `K`-basis of `D^m` that is an `𝒪_K`-basis of `Λ_0`. As `δ_s` and the stabilizer of
`Λ_0` generate the unit group (`stdGen_eq_top`), `d` divides every `colOrd g`, and
`matDeg g = colOrd g / d` is an additive degree with `matDeg δ_s = s` and `matDeg = 0` on the
stabilizer of `Λ_0`. In particular `g Λ_0 = h Λ_s` implies `matDeg g = matDeg h + s`.

(Over a splitting field, `colDet g` is the `d`-th power of the reduced norm of `g`, so `matDeg g`
is the order of the reduced norm; the module does not use this description.) -/

noncomputable section

open Matrix ValuativeRel Module
open scoped WithZero

namespace Langlands.CentralDivision

universe u

/-! ### The normalized order of the local field -/

section Order

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The normalized integer order `-log v(a)` of an element of the local field (`0` at `0`). -/
def ordK (a : K) : ℤ :=
  -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K a))

variable {K}

theorem valueGroupWithZeroIsoInt_ne_zero {a : K} (ha : a ≠ 0) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K a) ≠ 0 := by
  simpa using ha

theorem ordK_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordK K (a * b) = ordK K a + ordK K b := by
  rw [ordK, ordK, ordK, map_mul, map_mul,
    WithZero.log_mul (valueGroupWithZeroIsoInt_ne_zero ha) (valueGroupWithZeroIsoInt_ne_zero hb)]
  ring

theorem ordK_one : ordK K (1 : K) = 0 := by
  simp [ordK]

theorem ordK_prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ordK K (∏ i ∈ s, f i) = ∑ i ∈ s, ordK K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordK_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ordK_mul (hf i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- An integral nonzero element has nonnegative order. -/
theorem ordK_nonneg {a : K} (ha : a ≠ 0) (h : valuation K a ≤ 1) : 0 ≤ ordK K a := by
  have h1 : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K a) ≤ 1 := by
    rw [← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)]
    exact (map_le_map_iff _).mpr h
  have h2 := (WithZero.log_le_log (valueGroupWithZeroIsoInt_ne_zero ha) one_ne_zero).mpr h1
  rw [WithZero.log_one] at h2
  rw [ordK]
  omega

/-- An element that is integral together with an integral inverse has order zero. -/
theorem ordK_eq_zero_of_mul_eq_one {a b : K} (hab : a * b = 1) (ha : valuation K a ≤ 1)
    (hb : valuation K b ≤ 1) : ordK K a = 0 := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have h := ordK_mul ha0 hb0
  rw [hab, ordK_one] at h
  have := ordK_nonneg ha0 ha
  have := ordK_nonneg hb0 hb
  omega

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The determinant of a matrix with integral entries is integral. -/
theorem valuation_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (h : ∀ i j, valuation K (A i j) ≤ 1) : valuation K A.det ≤ 1 := by
  let A' : Matrix ι ι 𝒪[K] := fun i j => ⟨A i j, h i j⟩
  have hA : (algebraMap 𝒪[K] K).mapMatrix A' = A := by
    ext i j
    rfl
  have := RingHom.map_det (algebraMap 𝒪[K] K) A'
  rw [hA] at this
  rw [← this]
  exact A'.det.prop

end Order

/-! ### The column determinant -/

section ColumnDeterminant

variable (K D : Type u) [Field K] [DivisionRing D] [Algebra K D] (m : ℕ)

variable {K D m} in
/-- Left multiplication of column vectors by a matrix, as a `K`-linear map. -/
def mulVecLinK (g : Matrix (Fin m) (Fin m) D) : (Fin m → D) →ₗ[K] (Fin m → D) where
  toFun v := g *ᵥ v
  map_add' := mulVec_add g
  map_smul' c v := mulVec_smul g c v

variable {K D m} in
@[simp]
theorem mulVecLinK_apply (g : Matrix (Fin m) (Fin m) D) (v : Fin m → D) :
    mulVecLinK (K := K) g v = g *ᵥ v := rfl

/-- The `K`-linear determinant of left multiplication by a matrix on the column space `D^m`. -/
def colDet : Matrix (Fin m) (Fin m) D →* K where
  toFun g := LinearMap.det (mulVecLinK (K := K) g)
  map_one' := by
    have : mulVecLinK (K := K) (1 : Matrix (Fin m) (Fin m) D) = LinearMap.id :=
      LinearMap.ext fun v => by simp
    rw [this, LinearMap.det_id]
  map_mul' g h := by
    have : mulVecLinK (K := K) (g * h) = (mulVecLinK g).comp (mulVecLinK h) :=
      LinearMap.ext fun v => by simp [mulVec_mulVec]
    rw [this, LinearMap.det_comp]

variable {K D m}

theorem colDet_apply (g : Matrix (Fin m) (Fin m) D) :
    colDet K D m g = LinearMap.det (mulVecLinK (K := K) g) := rfl

/-- The column determinant of a diagonal matrix is the product of the norms of its entries. -/
theorem colDet_diagonal [FiniteDimensional K D] (x : Fin m → D) :
    colDet K D m (diagonal x) = ∏ a, Algebra.norm K (x a) := by
  have : mulVecLinK (K := K) (diagonal x) =
      LinearMap.pi fun a => (Algebra.lmul K D (x a)).comp (LinearMap.proj a) := by
    ext v a
    simp [mulVec_diagonal, Algebra.coe_lmul_eq_mul]
  rw [colDet_apply, this, LinearMap.det_pi]
  rfl

theorem colDet_ne_zero (g : (Matrix (Fin m) (Fin m) D)ˣ) : colDet K D m g ≠ 0 :=
  (Units.map (colDet K D m) g).ne_zero

end ColumnDeterminant


variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-! ### Orders of norms -/

variable {D} in
/-- The order of the norm `N_{D/K} x` is the reduced degree times `ordD x`. -/
theorem ordK_norm (x : D) :
    ordK K (Algebra.norm K x) = CentralSimple.reducedDegree K D * ordD K D x := by
  rw [ordK, ← localReducedNormIntValuation_pow, WithZero.log_pow, ordD, nsmul_eq_mul]
  ring

/-! ### An integral basis of `D` -/

section IntegralBasis

attribute [local instance] latticeIntegerAlgebra latticeIntegerTower

theorem localDivisionIntegerLattice_isTorsionFree :
    Module.IsTorsionFree 𝒪[K] (localDivisionIntegerLattice K D) := by
  refine .of_smul_eq_zero fun r x h => ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    have h' : (r : K) • (x : D) = 0 := by
      change algebraMap 𝒪[K] K r • (x : D) = 0
      rw [algebraMap_smul K r (x : D)]
      exact congrArg Subtype.val h
    rcases smul_eq_zero.mp h' with h1 | h1
    · exact absurd (Subtype.ext h1) hr
    · exact Subtype.ext h1

attribute [local instance] localDivisionIntegerLattice_isTorsionFree localDivisionIntegerLattice_finite

/-- The index type of an `𝒪_K`-basis of `𝒪_D`. -/
def IntegralIndex : Type u :=
  Module.Free.ChooseBasisIndex 𝒪[K] (localDivisionIntegerLattice K D)

instance : Fintype (IntegralIndex K D) :=
  inferInstanceAs (Fintype (Module.Free.ChooseBasisIndex 𝒪[K] (localDivisionIntegerLattice K D)))

instance : DecidableEq (IntegralIndex K D) := Classical.decEq _

/-- An `𝒪_K`-basis of the free `𝒪_K`-module `𝒪_D`. -/
def integerLatticeBasis : Basis (IntegralIndex K D) 𝒪[K] (localDivisionIntegerLattice K D) :=
  Module.Free.chooseBasis _ _

theorem linearIndependent_integerLatticeBasis :
    LinearIndependent K fun i => (integerLatticeBasis K D i : D) :=
  haveI : IsFractionRing 𝒪[K] K := (Valuation.integer.integers (valuation K)).isFractionRing
  (LinearIndependent.iff_fractionRing 𝒪[K] K).mp
    ((integerLatticeBasis K D).linearIndependent.map' (localDivisionIntegerLattice K D).subtype
      (Submodule.ker_subtype _))

theorem span_integerLatticeBasis :
    ⊤ ≤ Submodule.span K (Set.range fun i => (integerLatticeBasis K D i : D)) := by
  rw [← localDivisionIntegerLattice_span K D, Submodule.span_le]
  intro x hx
  have hmem : (⟨x, hx⟩ : localDivisionIntegerLattice K D) ∈
      Submodule.span 𝒪[K] (Set.range (integerLatticeBasis K D)) := by
    rw [(integerLatticeBasis K D).span_eq]
    trivial
  have h2 := Submodule.mem_map_of_mem (f := (localDivisionIntegerLattice K D).subtype) hmem
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact Submodule.span_le_restrictScalars 𝒪[K] K _ h2

/-- A `K`-basis of `D` which is an `𝒪_K`-basis of `𝒪_D`. -/
def integralBasis : Basis (IntegralIndex K D) K D :=
  Basis.mk (linearIndependent_integerLatticeBasis K D) (span_integerLatticeBasis K D)

theorem integralBasis_apply (i : IntegralIndex K D) :
    integralBasis K D i = (integerLatticeBasis K D i : D) :=
  Basis.mk_apply _ _ i

variable {K D}

theorem integralBasis_mem_lattice_zero (i : IntegralIndex K D) :
    integralBasis K D i ∈ lattice K D 0 := by
  rw [integralBasis_apply, mem_lattice_zero_iff_le_one]
  exact (integerLatticeBasis K D i).prop

/-- The coordinates of an element of `𝒪_D` in the integral basis are integral. -/
theorem valuation_integralBasis_repr_le_one {x : D} (hx : x ∈ lattice K D 0)
    (i : IntegralIndex K D) : valuation K ((integralBasis K D).repr x i) ≤ 1 := by
  have hx' : x ∈ localDivisionIntegerLattice K D := mem_lattice_zero_iff_le_one.mp hx
  set c := (integerLatticeBasis K D).repr ⟨x, hx'⟩
  have hsum : x = ∑ j, ((c j : 𝒪[K]) : K) • integralBasis K D j := by
    have h := congrArg Subtype.val ((integerLatticeBasis K D).sum_repr ⟨x, hx'⟩)
    rw [Submodule.coe_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Submodule.coe_smul, integralBasis_apply]
    exact (algebraMap_smul K (c j) _).symm
  have hrepr : (integralBasis K D).equivFun x = fun j => ((c j : 𝒪[K]) : K) := by
    rw [hsum, ← (integralBasis K D).equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  have := congrFun hrepr i
  rw [Basis.equivFun_apply] at this
  rw [this]
  exact (c i).prop

end IntegralBasis

variable {K D} {m : ℕ}

/-- A matrix with entries in `𝒪_D` has integral column determinant. -/
theorem valuation_colDet_le_one {g : Matrix (Fin m) (Fin m) D}
    (hg : ∀ a b, g a b ∈ lattice K D 0) : valuation K (colDet K D m g) ≤ 1 := by
  classical
  let B := Pi.basis fun _ : Fin m => integralBasis K D
  rw [colDet_apply, ← LinearMap.det_toMatrix B]
  refine valuation_det_le_one _ fun p q => ?_
  rw [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, mulVecLinK_apply, mulVec_single]
  refine valuation_integralBasis_repr_le_one ?_ _
  have := mul_mem_lattice (hg p.1 q.1) (integralBasis_mem_lattice_zero (K := K) (D := D) q.2)
  simpa using this

/-! ### The column order and the degree -/

variable (K D m) in
/-- The order `ord_K (colDet g)` of an invertible matrix. -/
def colOrd (g : (Matrix (Fin m) (Fin m) D)ˣ) : ℤ := ordK K (colDet K D m g)

omit [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem colOrd_mul (g h : (Matrix (Fin m) (Fin m) D)ˣ) :
    colOrd K D m (g * h) = colOrd K D m g + colOrd K D m h := by
  rw [colOrd, colOrd, colOrd, Units.val_mul, map_mul, ordK_mul (colDet_ne_zero g) (colDet_ne_zero h)]

omit [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem colOrd_one : colOrd K D m 1 = 0 := by
  rw [colOrd, Units.val_one, map_one, ordK_one]

omit [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem colOrd_inv (g : (Matrix (Fin m) (Fin m) D)ˣ) : colOrd K D m g⁻¹ = -colOrd K D m g := by
  have := colOrd_mul (K := K) g g⁻¹
  rw [mul_inv_cancel, colOrd_one] at this
  omega

theorem colOrd_stdDiag (hm : 0 < m) (s : ℤ) :
    colOrd K D m (stdDiag K D m s) = CentralSimple.reducedDegree K D * s := by
  rw [colOrd]
  change ordK K (colDet K D m (diagonal fun a => uniformizer K D ^ stdExp m s a)) = _
  rw [colDet_diagonal, ordK_prod _ _ fun a _ =>
      (Algebra.norm_ne_zero_iff (R := K)).mpr (zpow_ne_zero _ (uniformizer_ne_zero K D))]
  simp_rw [ordK_norm K, ordD_uniformizer_zpow]
  rw [← Finset.mul_sum, sum_stdExp hm]

theorem single_one_mem_stdLattice_zero (b : Fin m) :
    Pi.single b (1 : D) ∈ stdLattice K D m 0 := by
  refine mem_stdLattice.mpr fun a => ?_
  rw [stdExp_zero]
  by_cases h : a = b
  · subst h
    rw [Pi.single_eq_same, mem_lattice_iff_of_ne_zero one_ne_zero, ordD_one]
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- A matrix mapping `Λ_0` into itself has entries in `𝒪_D`. -/
theorem entry_mem_lattice_zero {g : Matrix (Fin m) (Fin m) D}
    (hg : latMap m g (stdLattice K D m 0) ≤ stdLattice K D m 0) (a b : Fin m) :
    g a b ∈ lattice K D 0 := by
  have h := hg (mem_latMap.mpr ⟨_, single_one_mem_stdLattice_zero b, rfl⟩)
  have := mem_stdLattice.mp h a
  simpa [stdExp_zero, mulVec_single] using this

theorem colOrd_eq_zero_of_mem_latStab {g : (Matrix (Fin m) (Fin m) D)ˣ}
    (hg : g ∈ latStab D m (stdLattice K D m 0)) : colOrd K D m g = 0 := by
  have hg' : g⁻¹ ∈ latStab D m (stdLattice K D m 0) := inv_mem hg
  refine ordK_eq_zero_of_mul_eq_one (b := colDet K D m ↑g⁻¹) ?_
    (valuation_colDet_le_one (entry_mem_lattice_zero (mem_latStab.mp hg).le))
    (valuation_colDet_le_one (entry_mem_lattice_zero (mem_latStab.mp hg').le))
  rw [← map_mul, Units.mul_inv, map_one]

variable (K D m) in
/-- The invertible matrices whose column order is divisible by the reduced degree. -/
def colOrdDvdSubgroup : Subgroup (Matrix (Fin m) (Fin m) D)ˣ where
  carrier := {g | (CentralSimple.reducedDegree K D : ℤ) ∣ colOrd K D m g}
  one_mem' := by
    change _ ∣ colOrd K D m 1
    rw [colOrd_one]
    exact dvd_zero _
  mul_mem' {g h} hg hh := by
    change _ ∣ colOrd K D m (g * h)
    rw [colOrd_mul]
    exact dvd_add hg hh
  inv_mem' {g} hg := by
    change _ ∣ colOrd K D m g⁻¹
    rw [colOrd_inv]
    exact (dvd_neg).mpr hg

theorem reducedDegree_dvd_colOrd (hm : 0 < m) (g : (Matrix (Fin m) (Fin m) D)ˣ) :
    (CentralSimple.reducedDegree K D : ℤ) ∣ colOrd K D m g := by
  have hle : stdGen K D m ≤ colOrdDvdSubgroup K D m := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro x (⟨s, rfl⟩ | hx)
    · change _ ∣ colOrd K D m (stdDiag K D m s)
      rw [colOrd_stdDiag hm]
      exact dvd_mul_right _ _
    · change _ ∣ colOrd K D m x
      rw [colOrd_eq_zero_of_mem_latStab hx]
      exact dvd_zero _
  rw [stdGen_eq_top] at hle
  exact hle (Subgroup.mem_top g)

variable (K D m) in
/-- The degree `colOrd g / d` of an invertible matrix: the order of its reduced norm. -/
def matDeg (g : (Matrix (Fin m) (Fin m) D)ˣ) : ℤ :=
  colOrd K D m g / CentralSimple.reducedDegree K D

theorem matDeg_mul (hm : 0 < m) (g h : (Matrix (Fin m) (Fin m) D)ˣ) :
    matDeg K D m (g * h) = matDeg K D m g + matDeg K D m h := by
  rw [matDeg, matDeg, matDeg, colOrd_mul,
    Int.add_ediv_of_dvd_left (reducedDegree_dvd_colOrd hm g)]

omit [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem matDeg_one : matDeg K D m 1 = 0 := by
  rw [matDeg, colOrd_one, Int.zero_ediv]

theorem matDeg_inv (hm : 0 < m) (g : (Matrix (Fin m) (Fin m) D)ˣ) :
    matDeg K D m g⁻¹ = -matDeg K D m g := by
  have := matDeg_mul (K := K) hm g g⁻¹
  rw [mul_inv_cancel, matDeg_one] at this
  omega

theorem matDeg_stdDiag (hm : 0 < m) (s : ℤ) : matDeg K D m (stdDiag K D m s) = s := by
  rw [matDeg, colOrd_stdDiag hm, Int.mul_ediv_cancel_left]
  exact_mod_cast (CentralSimple.reducedDegree_pos K D).ne'

theorem matDeg_eq_zero_of_mem_latStab {g : (Matrix (Fin m) (Fin m) D)ˣ}
    (hg : g ∈ latStab D m (stdLattice K D m 0)) : matDeg K D m g = 0 := by
  rw [matDeg, colOrd_eq_zero_of_mem_latStab hg, Int.zero_ediv]

/-- For `m > 0`, if `g Λ_0 = h Λ_s` then `matDeg g = matDeg h + s`. -/
theorem matDeg_eq_of_latMap_eq (hm : 0 < m) {g h : (Matrix (Fin m) (Fin m) D)ˣ} {s : ℤ}
    (hgh : latMap m ↑g (stdLattice K D m 0) = latMap m ↑h (stdLattice K D m s)) :
    matDeg K D m g = matDeg K D m h + s := by
  have hmem : (h * stdDiag K D m s)⁻¹ * g ∈ latStab D m (stdLattice K D m 0) := by
    rw [mem_latStab, Units.val_mul, latMap_mul, hgh, ← latMap_stdDiag (K := K) (D := D) (m := m) s,
      ← latMap_mul, ← Units.val_mul, ← latMap_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel,
      Units.val_one, latMap_one]
  have h1 := matDeg_eq_zero_of_mem_latStab hmem
  rw [matDeg_mul hm, matDeg_inv hm, matDeg_mul hm, matDeg_stdDiag hm] at h1
  omega

end Langlands.CentralDivision
