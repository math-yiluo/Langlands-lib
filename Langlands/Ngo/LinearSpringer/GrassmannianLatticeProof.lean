import Langlands.Ngo.LinearSpringer.GrassmannianLatticeStatement

/-! # Lattices and the points of the affine Grassmannian of `GL_n` -/

noncomputable section

universe u

namespace Langlands.Ngo.LinearSpringer

open Matrix

variable {K : Type u} [Field K] {n : ℕ}

local notation "O" => PowerSeries K
local notation "F" => LaurentSeries K

theorem mem_standardLattice_iff (v : Fin n → F) :
    v ∈ standardLattice K n ↔ ∀ i, v i ∈ Set.range (algebraMap O F) := by
  constructor
  · rintro ⟨w, rfl⟩ i
    exact ⟨w i, rfl⟩
  · intro h
    choose w hw using h
    exact ⟨w, funext fun i => hw i⟩

theorem latticeOf_mul (g h : GL (Fin n) F) :
    latticeOf (g * h) = (latticeOf h).map
      ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)).restrictScalars O) := by
  unfold latticeOf
  rw [← Submodule.map_comp]
  congr 1
  ext v : 1
  simp

/-- A matrix with integral entries maps the standard lattice into itself. -/
theorem map_le_standardLattice_of_integral (A : Matrix (Fin n) (Fin n) O) :
    (standardLattice K n).map ((Matrix.mulVecLin (A.map (algebraMap O F))).restrictScalars O)
      ≤ standardLattice K n := by
  rintro _ ⟨v, ⟨w, rfl⟩, rfl⟩
  refine ⟨A *ᵥ w, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, LinearMap.pi_apply]

/-- If a matrix maps the standard lattice into itself, its entries are integral. -/
theorem integral_of_map_le (a : Matrix (Fin n) (Fin n) F)
    (h : (standardLattice K n).map ((Matrix.mulVecLin a).restrictScalars O)
      ≤ standardLattice K n) :
    ∃ A : Matrix (Fin n) (Fin n) O, A.map (algebraMap O F) = a := by
  have key : ∀ i j, a i j ∈ Set.range (algebraMap O F) := by
    intro i j
    have hmem : a *ᵥ Pi.single j 1 ∈ standardLattice K n := by
      apply h
      refine ⟨Pi.single j 1, ⟨Pi.single j 1, ?_⟩, rfl⟩
      ext k
      by_cases hk : k = j
      · subst hk; simp [LinearMap.pi_apply]
      · simp [LinearMap.pi_apply, hk]
    rw [mem_standardLattice_iff] at hmem
    simpa [Matrix.mulVec_single] using hmem i
  choose A hA using key
  exact ⟨Matrix.of A, Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Matrix.of_apply]; exact hA i j⟩

theorem latticeOf_one : latticeOf (1 : GL (Fin n) F) = standardLattice K n := by
  unfold latticeOf
  convert Submodule.map_id (standardLattice K n)
  ext v : 1
  simp

theorem latticeOf_le_of_mem {u : GL (Fin n) F} (hu : u ∈ integralGL K n) :
    latticeOf u ≤ standardLattice K n := by
  obtain ⟨U, rfl⟩ := hu
  exact map_le_standardLattice_of_integral (U : Matrix (Fin n) (Fin n) O)

theorem latticeOf_eq_of_mem {u : GL (Fin n) F} (hu : u ∈ integralGL K n) :
    latticeOf u = standardLattice K n := by
  refine le_antisymm (latticeOf_le_of_mem hu) ?_
  have h1 := latticeOf_le_of_mem ((integralGL K n).inv_mem hu)
  calc standardLattice K n = latticeOf (u * u⁻¹) := by rw [mul_inv_cancel, latticeOf_one]
    _ = (latticeOf u⁻¹).map ((Matrix.mulVecLin (u : Matrix (Fin n) (Fin n) F)).restrictScalars O) :=
        latticeOf_mul _ _
    _ ≤ latticeOf u := Submodule.map_mono h1

theorem mem_of_latticeOf_eq {a : GL (Fin n) F} (ha : latticeOf a = standardLattice K n) :
    a ∈ integralGL K n := by
  have hinv : latticeOf a⁻¹ = standardLattice K n := by
    have := latticeOf_mul a⁻¹ a
    rw [inv_mul_cancel, latticeOf_one, ha] at this
    exact this.symm
  obtain ⟨A, hA⟩ := integral_of_map_le (a : Matrix (Fin n) (Fin n) F) ha.le
  obtain ⟨B, hB⟩ := integral_of_map_le ((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) hinv.le
  have hinj : Function.Injective
      ((algebraMap O F).mapMatrix : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) F) := by
    intro X Y hXY
    refine Matrix.ext fun i j => ?_
    exact (IsFractionRing.injective O F) (congrFun (congrFun hXY i) j)
  have hAB : A * B = 1 := hinj (by
    rw [map_mul, map_one]
    change A.map _ * B.map _ = 1
    rw [hA, hB]
    exact a.mul_inv)
  have hBA : B * A = 1 := hinj (by
    rw [map_mul, map_one]
    change B.map _ * A.map _ = 1
    rw [hA, hB]
    exact a.inv_mul)
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  ext i j : 2
  simp [← hA]

/-- Two matrices give the same lattice exactly when they represent the same coset. -/
theorem latticeOf_eq_iff (g h : GL (Fin n) F) :
    latticeOf g = latticeOf h ↔ (g : Grassmannian K n) = h := by
  rw [QuotientGroup.eq]
  constructor
  · intro hgh
    apply mem_of_latticeOf_eq
    rw [latticeOf_mul, ← hgh, ← latticeOf_mul, inv_mul_cancel, latticeOf_one]
  · intro hu
    have h' : h = g * (g⁻¹ * h) := by group
    rw [h', latticeOf_mul, latticeOf_eq_of_mem hu]
    rfl

theorem includeStd_apply (w : Fin n → O) :
    (LinearMap.pi fun i : Fin n =>
      (Algebra.linearMap O F).comp (LinearMap.proj (R := O) (φ := fun _ : Fin n => O) i)) w =
      fun j => algebraMap O F (w j) := by
  ext j
  simp [LinearMap.pi_apply]

theorem mulVec_algebraMap (M : Matrix (Fin n) (Fin n) F) (w : Fin n → O) :
    M *ᵥ (fun j => algebraMap O F (w j)) = ∑ j, w j • (fun i => M i j) := by
  ext1 i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Algebra.smul_def]
  exact Finset.sum_congr rfl fun j _ => mul_comm (M i j) (algebraMap O F (w j))

/-- The image of the standard lattice consists of integral combinations of the columns. -/
theorem mem_latticeOf_iff (g : GL (Fin n) F) (v : Fin n → F) :
    v ∈ latticeOf g ↔ ∃ w : Fin n → O,
      v = ∑ j, w j • (fun i => (g : Matrix (Fin n) (Fin n) F) i j) := by
  unfold latticeOf standardLattice
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w, ?_⟩
    rw [LinearMap.restrictScalars_apply, includeStd_apply, Matrix.mulVecLin_apply]
    exact mulVec_algebraMap (g : Matrix (Fin n) (Fin n) F) w
  · rintro ⟨w, rfl⟩
    refine ⟨fun j => algebraMap O F (w j), ⟨w, includeStd_apply w⟩, ?_⟩
    rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
    exact mulVec_algebraMap (g : Matrix (Fin n) (Fin n) F) w

theorem standardLattice_fg : (standardLattice K n).FG := by
  unfold standardLattice
  rw [LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

theorem isLattice_latticeOf (g : GL (Fin n) F) :
    Submodule.IsLattice F (latticeOf g) where
  fg := standardLattice_fg.map _
  span_eq_top := by
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v = ∑ j, ((g⁻¹ : GL (Fin n) F) *ᵥ v) j •
        (fun i => (g : Matrix (Fin n) (Fin n) F) i j) := by
      have h1 : (g : Matrix (Fin n) (Fin n) F) *ᵥ ((g⁻¹ : GL (Fin n) F) *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
      conv_lhs => rw [← h1]
      ext1 i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hv]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [SetLike.mem_coe, mem_latticeOf_iff]
    refine ⟨Pi.single j 1, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp

/-- An integral basis of a lattice gives the columns of a matrix representing it. -/
theorem exists_latticeOf_eq (L : Submodule O (Fin n → F)) (hL : Submodule.IsLattice F L) :
    ∃ g : GL (Fin n) F, latticeOf g = L := by
  have hfin : Module.finrank O L = n := by
    simpa using Submodule.IsLattice.finrank_of_pi (R := O) (K := F) L
  let b : Module.Basis (Fin n) O L := Module.finBasisOfFinrankEq O L hfin
  let bF : Module.Basis (Fin n) F (Fin n → F) := b.extendOfIsLattice F
  let e := Pi.basisFun F (Fin n)
  let g : GL (Fin n) F := ⟨e.toMatrix bF, bF.toMatrix e,
    e.toMatrix_mul_toMatrix_flip bF, bF.toMatrix_mul_toMatrix_flip e⟩
  refine ⟨g, ?_⟩
  have hg : ∀ j, (fun i => (g : Matrix (Fin n) (Fin n) F) i j) = (b j : Fin n → F) := by
    intro j
    ext i
    simp [g, e, bF, Module.Basis.toMatrix_apply, Module.Basis.extendOfIsLattice_apply]
  ext v
  rw [mem_latticeOf_iff]
  simp_rw [hg]
  constructor
  · rintro ⟨w, rfl⟩
    exact L.sum_mem fun j _ => L.smul_mem _ (b j).2
  · intro hv
    refine ⟨b.repr ⟨v, hv⟩, ?_⟩
    have h2 := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm

/-- The cosets of the integral general linear group classify lattices. -/
theorem grassmannianLattice : GrassmannianLatticeStatement.{u} := by
  intro K _ n
  exact ⟨latticeOf_eq_iff, isLattice_latticeOf, exists_latticeOf_eq⟩

end Langlands.Ngo.LinearSpringer
