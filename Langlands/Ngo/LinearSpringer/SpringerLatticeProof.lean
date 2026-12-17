import Langlands.Ngo.LinearSpringer.SpringerLatticeStatement
import Langlands.Ngo.LinearSpringer.GrassmannianLatticeProof
import Langlands.LinearAlgebra.RegularMatrixCyclicProof

/-! # Points of the linear affine Springer fibre as lattices over the spectral order: proof -/

noncomputable section

open Polynomial Matrix

universe u

namespace Langlands.Ngo.LinearSpringer

namespace SpringerLattice

variable {K : Type u} [Field K] {n : ℕ}

local notation "O" => PowerSeries K
local notation "F" => LaurentSeries K

/-! ### Reduction modulo `t` -/

/-- The vector of constant coefficients of a vector over `K[[t]]`. -/
def reduceVec (w : Fin n → O) : Fin n → K := fun i => PowerSeries.constantCoeff (w i)

theorem reduction_eq_mapMatrix (A : Matrix (Fin n) (Fin n) O) :
    reduction A = (PowerSeries.constantCoeff : O →+* K).mapMatrix A := rfl

theorem reduceVec_mulVec (A : Matrix (Fin n) (Fin n) O) (w : Fin n → O) :
    reduceVec (A *ᵥ w) = reduction A *ᵥ reduceVec w := by
  funext i
  exact RingHom.map_mulVec _ A w i

theorem mapMatrix_aeval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    f.mapMatrix (aeval M q) = aeval (f.mapMatrix M) (q.map f) := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext c i j
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply,
    Matrix.algebraMap_matrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem map_aeval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    (aeval M q).map f = aeval (M.map f) (q.map f) :=
  mapMatrix_aeval f M q

theorem reduction_aeval (M : Matrix (Fin n) (Fin n) O) (q : O[X]) :
    reduction (aeval M q) = aeval (reduction M) (q.map PowerSeries.constantCoeff) :=
  map_aeval _ M q

theorem reduceVec_const (v : Fin n → K) : reduceVec (fun i => PowerSeries.C (v i)) = v := by
  funext i
  simp [reduceVec]

/-! ### Integral cyclic vectors -/

/-- The integral Krylov matrix with columns `w, M w, …, M^(n-1) w`. -/
def krylov (M : Matrix (Fin n) (Fin n) O) (w : Fin n → O) : Matrix (Fin n) (Fin n) O :=
  fun i j => (M ^ (j : ℕ) *ᵥ w) i

theorem reduction_krylov (M : Matrix (Fin n) (Fin n) O) (w : Fin n → O) :
    reduction (krylov M w) = cyclicVectorMatrix (reduction M) (reduceVec w) := by
  ext i j
  change PowerSeries.constantCoeff ((M ^ (j : ℕ) *ᵥ w) i) = _
  rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, map_pow]
  rfl

theorem krylov_mulVec' (M : Matrix (Fin n) (Fin n) O) (w c : Fin n → O) :
    krylov M w *ᵥ c = ∑ j, c j • (M ^ (j : ℕ) *ᵥ w) := by
  funext i
  simp only [mulVec, dotProduct, krylov, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem krylov_mulVec (M : Matrix (Fin n) (Fin n) O) (w c : Fin n → O) :
    krylov M w *ᵥ c = aeval M (∑ j : Fin n, monomial (j : ℕ) (c j)) *ᵥ w := by
  rw [krylov_mulVec']
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, sum_mulVec, smul_mulVec]

/-- A matrix over `K[[t]]` with regular reduction has a vector generating `K[[t]]^n` over
`K[[t]][M]`. -/
theorem exists_integral_cyclic {M : Matrix (Fin n) (Fin n) O} (hM : IsRegularMatrix (reduction M)) :
    ∃ w : Fin n → O, ∀ u : Fin n → O, ∃ q : O[X], aeval M q *ᵥ w = u := by
  obtain ⟨v, hv⟩ := (regularMatrixCyclic K n (reduction M)).mp hM
  refine ⟨fun i => PowerSeries.C (v i), fun u => ?_⟩
  have hdet : IsUnit (krylov M fun i => PowerSeries.C (v i)).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, ← reduction_eq_mapMatrix,
      reduction_krylov, reduceVec_const]
    exact isUnit_iff_ne_zero.mpr hv
  obtain ⟨c, hc⟩ := (mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hdet)) u
  exact ⟨_, (krylov_mulVec _ _ c).symm.trans hc⟩

/-- Conversely, a vector generating `K[[t]]^n` over `K[[t]][M]` makes the reduction regular. -/
theorem isRegularMatrix_reduction_of_cyclic {M : Matrix (Fin n) (Fin n) O} (w : Fin n → O)
    (hw : ∀ u : Fin n → O, ∃ q : O[X], aeval M q *ᵥ w = u) :
    IsRegularMatrix (reduction M) := by
  refine (regularMatrixCyclic K n (reduction M)).mpr
    (RegularMatrixCyclic.hasCyclicMatrixVector_of_forall_aeval (reduceVec w) fun v => ?_)
  obtain ⟨q, hq⟩ := hw fun i => PowerSeries.C (v i)
  refine ⟨q.map PowerSeries.constantCoeff, ?_⟩
  rw [← reduction_aeval, ← reduceVec_mulVec, hq, reduceVec_const]

/-! ### Lattices in `K((t))^n` -/

/-- The inclusion `K[[t]]^n → K((t))^n`. -/
def incl (w : Fin n → O) : Fin n → F := fun i => algebraMap O F (w i)

theorem incl_injective : Function.Injective (incl (K := K) (n := n)) := by
  intro w w' h
  funext i
  exact IsFractionRing.injective O F (congrFun h i)

theorem mem_standardLattice_iff' (x : Fin n → F) :
    x ∈ standardLattice K n ↔ ∃ w : Fin n → O, incl w = x := by
  unfold standardLattice
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, (includeStd_apply w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, includeStd_apply w⟩

theorem mem_latticeOf_iff' (g : GL (Fin n) F) (x : Fin n → F) :
    x ∈ latticeOf g ↔ ∃ w : Fin n → O, (g : Matrix (Fin n) (Fin n) F) *ᵥ incl w = x := by
  unfold latticeOf
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, rfl⟩ := (mem_standardLattice_iff' y).mp hy
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨incl w, (mem_standardLattice_iff' _).mpr ⟨w, rfl⟩, rfl⟩

theorem map_mulVec_incl (A : Matrix (Fin n) (Fin n) O) (w : Fin n → O) :
    A.map (algebraMap O F) *ᵥ incl w = incl (A *ᵥ w) := by
  funext i
  exact (RingHom.map_mulVec (algebraMap O F) A w i).symm

theorem glMulVec_injective (g : GL (Fin n) F) :
    Function.Injective ((g : Matrix (Fin n) (Fin n) F) *ᵥ ·) := by
  intro x y h
  have h' := congrArg (((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ ·) h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using h'

theorem semiconj_aeval {R : Type*} [CommRing R] {g A C : Matrix (Fin n) (Fin n) R}
    (h : g * A = C * g) (p : R[X]) : g * aeval A p = aeval C p * g := by
  have hs : SemiconjBy g A C := h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial d c =>
    rw [aeval_monomial, aeval_monomial]
    exact SemiconjBy.mul_right (Algebra.commutes c g).symm (hs.pow_right d)

theorem mul_adInv (g : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) O) :
    (g : Matrix (Fin n) (Fin n) F) * adInv g γ = γ.map (algebraMap O F) * g := by
  simp only [adInv, ← mul_assoc, Units.mul_inv, one_mul]

theorem mulVec_incl_aeval {g : GL (Fin n) F} {γ δ : Matrix (Fin n) (Fin n) O}
    (hδ : δ.map (algebraMap O F) = adInv g γ) (q : O[X]) (w : Fin n → O) :
    (g : Matrix (Fin n) (Fin n) F) *ᵥ incl (aeval δ q *ᵥ w) =
      aeval (γ.map (algebraMap O F)) (q.map (algebraMap O F)) *ᵥ
        ((g : Matrix (Fin n) (Fin n) F) *ᵥ incl w) := by
  rw [← map_mulVec_incl, map_aeval, hδ, mulVec_mulVec, semiconj_aeval (mul_adInv g γ),
    ← mulVec_mulVec]

/-- `ad(g)⁻¹ γ` is integral exactly when `g K[[t]]^n` is stable under `γ`. -/
theorem hasIntegralEntries_iff (g : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) O) :
    HasIntegralEntries (adInv g γ) ↔
      ∀ x ∈ latticeOf g, γ.map (algebraMap O F) *ᵥ x ∈ latticeOf g := by
  constructor
  · rintro ⟨δ, hδ⟩ x hx
    have hδ' : δ.map (algebraMap O F) = adInv g γ := hδ
    obtain ⟨w, rfl⟩ := (mem_latticeOf_iff' g x).mp hx
    refine (mem_latticeOf_iff' g _).mpr ⟨δ *ᵥ w, ?_⟩
    rw [← map_mulVec_incl, mulVec_mulVec, hδ', mul_adInv, ← mulVec_mulVec]
  · intro h
    obtain ⟨A, hA⟩ := integral_of_map_le (adInv g γ) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, rfl⟩ := (mem_standardLattice_iff' y).mp hy
      obtain ⟨w', hw'⟩ := (mem_latticeOf_iff' g _).mp (h _ ((mem_latticeOf_iff' g _).mpr ⟨w, rfl⟩))
      refine (mem_standardLattice_iff' _).mpr ⟨w', ?_⟩
      change incl w' = adInv g γ *ᵥ incl w
      rw [← glMulVec_injective g |>.eq_iff]
      rw [hw', mulVec_mulVec, mulVec_mulVec, mul_adInv])
    exact ⟨A, hA⟩

/-- A lattice generated by one vector over `K[[t]][γ]`. -/
def IsCyclicLattice (γ : Matrix (Fin n) (Fin n) O) (L : Submodule O (Fin n → F))
    (y : Fin n → F) : Prop :=
  ∀ x, x ∈ L ↔ ∃ q : O[X], aeval (γ.map (algebraMap O F)) (q.map (algebraMap O F)) *ᵥ y = x

theorem regular_iff (g : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) O) :
    (∃ δ : Matrix (Fin n) (Fin n) O, δ.map (algebraMap O F) = adInv g γ ∧
      IsRegularMatrix (reduction δ)) ↔ ∃ y, IsCyclicLattice γ (latticeOf g) y := by
  constructor
  · rintro ⟨δ, hδ, hreg⟩
    obtain ⟨w, hw⟩ := exists_integral_cyclic hreg
    refine ⟨(g : Matrix (Fin n) (Fin n) F) *ᵥ incl w, fun x => ?_⟩
    rw [mem_latticeOf_iff']
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨q, rfl⟩ := hw u
      exact ⟨q, (mulVec_incl_aeval hδ q w).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨aeval δ q *ᵥ w, mulVec_incl_aeval hδ q w⟩
  · rintro ⟨y, hy⟩
    have hstab : ∀ x ∈ latticeOf g, γ.map (algebraMap O F) *ᵥ x ∈ latticeOf g := by
      intro x hx
      obtain ⟨q, rfl⟩ := (hy x).mp hx
      refine (hy _).mpr ⟨X * q, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X, ← mulVec_mulVec]
    obtain ⟨δ, hδ⟩ := (hasIntegralEntries_iff g γ).mpr hstab
    have hδ' : δ.map (algebraMap O F) = adInv g γ := hδ
    refine ⟨δ, hδ', ?_⟩
    obtain ⟨w, hw⟩ := (mem_latticeOf_iff' g y).mp ((hy y).mpr ⟨1, by simp⟩)
    refine isRegularMatrix_reduction_of_cyclic w fun u => ?_
    obtain ⟨q, hq⟩ := (hy _).mp ((mem_latticeOf_iff' g _).mpr ⟨u, rfl⟩)
    refine ⟨q, incl_injective (glMulVec_injective g ?_)⟩
    change (g : Matrix (Fin n) (Fin n) F) *ᵥ incl (aeval δ q *ᵥ w) =
      (g : Matrix (Fin n) (Fin n) F) *ᵥ incl u
    rw [mulVec_incl_aeval hδ' q w, hw, hq]

theorem mem_springerPoints_iff (g : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) O) :
    (g : Grassmannian K n) ∈ springerPoints γ ↔
      ∀ x ∈ latticeOf g, γ.map (algebraMap O F) *ᵥ x ∈ latticeOf g := by
  constructor
  · rintro ⟨g', hg', hint⟩
    rw [← (latticeOf_eq_iff g' g).mpr hg']
    exact (hasIntegralEntries_iff g' γ).mp hint
  · intro h
    exact ⟨g, rfl, (hasIntegralEntries_iff g γ).mpr h⟩

theorem mem_regularSpringerPoints_iff (g : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) O) :
    (g : Grassmannian K n) ∈ regularSpringerPoints γ ↔
      ∃ y, IsCyclicLattice γ (latticeOf g) y := by
  constructor
  · rintro ⟨g', hg', h⟩
    rw [← (latticeOf_eq_iff g' g).mpr hg']
    exact (regular_iff g' γ).mp h
  · intro h
    exact ⟨g, rfl, (regular_iff g γ).mpr h⟩

/-! ### Transport to the spectral algebra -/

theorem orderMap_root (P : Polynomial O) :
    orderMap P (AdjoinRoot.root P) = AdjoinRoot.root (genericPolynomial P) :=
  AdjoinRoot.map_root _ _ _ dvd_rfl

theorem orderMap_mk (P : Polynomial O) (q : O[X]) :
    orderMap P (AdjoinRoot.mk P q) =
      aeval (AdjoinRoot.root (genericPolynomial P)) (q.map (algebraMap O F)) := by
  rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, orderMap_root,
    Polynomial.aeval_map_algebraMap]

theorem mem_orderMultiple_iff {P : Polynomial O} (e x : E P) :
    x ∈ orderMultiple P e ↔ ∃ b : B P, orderMap P b * e = x := by
  unfold orderMultiple
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, rfl⟩

theorem mem_transportLattice_iff {P : Polynomial O}
    (φ : (Fin n → F) ≃ₗ[F] E P) (g : GL (Fin n) F) (x : E P) :
    x ∈ transportLattice P φ g ↔ φ.symm x ∈ latticeOf g := by
  unfold transportLattice
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨φ.symm x, h, by simp⟩

/-- The image of a lattice under a `K((t))`-linear isomorphism is a lattice. -/
theorem isLattice_map_equiv {V W : Type*} [AddCommGroup V] [Module F V] [Module O V]
    [IsScalarTower O F V] [AddCommGroup W] [Module F W] [Module O W] [IsScalarTower O F W]
    (ψ : V ≃ₗ[F] W) (L : Submodule O V) (hL : Submodule.IsLattice F L) :
    Submodule.IsLattice F (L.map ((ψ : V →ₗ[F] W).restrictScalars O)) where
  fg := hL.fg.map _
  span_eq_top := by
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image,
      hL.span_eq_top, Submodule.map_top, LinearEquiv.range]

theorem intertwines_pow {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O}
    {φ : (Fin n → F) ≃ₗ[F] E P} (hφ : Intertwines P γ φ) (d : ℕ) (v : Fin n → F) :
    φ ((γ.map (algebraMap O F)) ^ d *ᵥ v) =
      AdjoinRoot.root (genericPolynomial P) ^ d * φ v := by
  have hφ' : ∀ v, φ (γ.map (algebraMap O F) *ᵥ v) =
      AdjoinRoot.root (genericPolynomial P) * φ v := hφ
  induction d generalizing v with
  | zero => simp
  | succ d ih => rw [pow_succ', ← mulVec_mulVec, hφ', ih, pow_succ', mul_assoc]

theorem intertwines_aeval {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O}
    {φ : (Fin n → F) ≃ₗ[F] E P} (hφ : Intertwines P γ φ) (p : F[X]) (v : Fin n → F) :
    φ (aeval (γ.map (algebraMap O F)) p *ᵥ v) =
      aeval (AdjoinRoot.root (genericPolynomial P)) p * φ v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, map_add, hp, hq, map_add, add_mul]
  | monomial d c =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, smul_mulVec,
      map_smul, intertwines_pow hφ, smul_mul_assoc]

theorem intertwines_orderMap {P : Polynomial O} {γ : Matrix (Fin n) (Fin n) O}
    {φ : (Fin n → F) ≃ₗ[F] E P} (hφ : Intertwines P γ φ) (q : O[X]) (v : Fin n → F) :
    φ (aeval (γ.map (algebraMap O F)) (q.map (algebraMap O F)) *ᵥ v) =
      orderMap P (AdjoinRoot.mk P q) * φ v := by
  rw [intertwines_aeval hφ, orderMap_mk]

theorem aeval_mulVec_mem {γ : Matrix (Fin n) (Fin n) O} {L : Submodule O (Fin n → F)}
    (hL : ∀ x ∈ L, γ.map (algebraMap O F) *ᵥ x ∈ L) (q : O[X]) {y : Fin n → F} (hy : y ∈ L) :
    aeval (γ.map (algebraMap O F)) (q.map (algebraMap O F)) *ᵥ y ∈ L := by
  have hpow : ∀ d : ℕ, (γ.map (algebraMap O F)) ^ d *ᵥ y ∈ L := by
    intro d
    induction d with
    | zero => simpa using hy
    | succ d ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact hL _ ih
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, add_mulVec]
    exact L.add_mem hp hq
  | monomial d c =>
    rw [Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, smul_mulVec,
      algebraMap_smul]
    exact L.smul_mem c (hpow d)

/-! ### The three identifications -/

theorem springerPoints_iff_isBLattice {γ : Matrix (Fin n) (Fin n) O}
    {φ : (Fin n → F) ≃ₗ[F] E γ.charpoly} (hφ : Intertwines γ.charpoly γ φ)
    (g : GL (Fin n) F) :
    (g : Grassmannian K n) ∈ springerPoints γ ↔
      IsBLattice γ.charpoly (transportLattice γ.charpoly φ g) := by
  have hφ' : ∀ v, φ (γ.map (algebraMap O F) *ᵥ v) =
      AdjoinRoot.root (genericPolynomial γ.charpoly) * φ v := hφ
  rw [mem_springerPoints_iff]
  constructor
  · intro h
    refine ⟨isLattice_map_equiv φ _ (isLattice_latticeOf g), fun b x hx => ?_⟩
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [mem_transportLattice_iff] at hx ⊢
    have e : orderMap γ.charpoly (AdjoinRoot.mk γ.charpoly q) * x =
        φ (aeval (γ.map (algebraMap O F)) (q.map (algebraMap O F)) *ᵥ φ.symm x) := by
      rw [intertwines_orderMap hφ, LinearEquiv.apply_symm_apply]
    rw [e, LinearEquiv.symm_apply_apply]
    exact aeval_mulVec_mem h q hx
  · intro h x hx
    have h2 := h.2 (AdjoinRoot.root _) (φ x)
      ((mem_transportLattice_iff _ _ _).mpr (by simpa using hx))
    rw [orderMap_root, ← hφ', mem_transportLattice_iff, LinearEquiv.symm_apply_apply] at h2
    exact h2

theorem exists_transportLattice_eq {P : Polynomial O} (φ : (Fin n → F) ≃ₗ[F] E P)
    (L : Submodule O (E P)) (hL : Submodule.IsLattice F L) :
    ∃ g : GL (Fin n) F, transportLattice P φ g = L := by
  obtain ⟨g, hg⟩ := exists_latticeOf_eq _ (isLattice_map_equiv φ.symm L hL)
  refine ⟨g, ?_⟩
  ext x
  rw [mem_transportLattice_iff, hg, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := φ.symm.injective hxy
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem regular_iff_orderMultiple {γ : Matrix (Fin n) (Fin n) O}
    {φ : (Fin n → F) ≃ₗ[F] E γ.charpoly} (hφ : Intertwines γ.charpoly γ φ)
    (g : GL (Fin n) F) :
    (g : Grassmannian K n) ∈ regularSpringerPoints γ ↔
      ∃ e : (E γ.charpoly)ˣ,
        transportLattice γ.charpoly φ g = orderMultiple γ.charpoly (e : E γ.charpoly) := by
  rw [mem_regularSpringerPoints_iff]
  constructor
  · rintro ⟨y, hy⟩
    have heq : transportLattice γ.charpoly φ g = orderMultiple γ.charpoly (φ y) := by
      ext x
      rw [mem_transportLattice_iff, hy, mem_orderMultiple_iff]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨AdjoinRoot.mk _ q, ?_⟩
        rw [← intertwines_orderMap hφ, hq, LinearEquiv.apply_symm_apply]
      · rintro ⟨b, hb⟩
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
        refine ⟨q, φ.injective ?_⟩
        rw [intertwines_orderMap hφ, hb, LinearEquiv.apply_symm_apply]
    have hlat : Submodule.IsLattice F (transportLattice γ.charpoly φ g) :=
      isLattice_map_equiv φ _ (isLattice_latticeOf g)
    rw [heq] at hlat
    have hle : Submodule.span F (orderMultiple γ.charpoly (φ y) : Set (E γ.charpoly)) ≤
        LinearMap.range (LinearMap.mulRight F (φ y)) := by
      rw [Submodule.span_le]
      rintro _ hz
      obtain ⟨b, rfl⟩ := (mem_orderMultiple_iff _ _).mp hz
      exact ⟨orderMap _ b, rfl⟩
    rw [hlat.span_eq_top] at hle
    obtain ⟨z, hz⟩ := hle (Submodule.mem_top (x := 1))
    have hunit : IsUnit (φ y) := IsUnit.of_mul_eq_one_right z hz
    exact ⟨hunit.unit, by rw [IsUnit.unit_spec]; exact heq⟩
  · rintro ⟨e, he⟩
    refine ⟨φ.symm e, fun x => ?_⟩
    have hx : x ∈ latticeOf g ↔ φ x ∈ transportLattice γ.charpoly φ g := by
      rw [mem_transportLattice_iff, LinearEquiv.symm_apply_apply]
    rw [hx, he, mem_orderMultiple_iff]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
      refine ⟨q, φ.injective ?_⟩
      rw [intertwines_orderMap hφ, LinearEquiv.apply_symm_apply, hb]
    · rintro ⟨q, rfl⟩
      exact ⟨AdjoinRoot.mk _ q, by rw [intertwines_orderMap hφ, LinearEquiv.apply_symm_apply]⟩

/-! ### Existence of an intertwining isomorphism -/

theorem exists_intertwines {γ : Matrix (Fin n) (Fin n) O}
    (hγ : IsRegularMatrix (reduction γ)) :
    ∃ φ : (Fin n → F) ≃ₗ[F] E γ.charpoly, Intertwines γ.charpoly γ φ := by
  have hchar : genericPolynomial γ.charpoly = (γ.map (algebraMap O F)).charpoly :=
    (Matrix.charpoly_map γ (algebraMap O F)).symm
  have hroot : aeval (γ.map (algebraMap O F)) (genericPolynomial γ.charpoly) = 0 := by
    rw [hchar]
    exact Matrix.aeval_self_charpoly _
  let Λ : E γ.charpoly →ₐ[F] Matrix (Fin n) (Fin n) F :=
    Ideal.Quotient.liftₐ (Ideal.span {genericPolynomial γ.charpoly})
      (aeval (γ.map (algebraMap O F))) (by
        intro a ha
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        rw [map_mul, hroot, mul_zero])
  have hΛmk : ∀ p : F[X], Λ (AdjoinRoot.mk _ p) = aeval (γ.map (algebraMap O F)) p :=
    fun p => rfl
  obtain ⟨w, hw⟩ := exists_integral_cyclic hγ
  let ψ : E γ.charpoly →ₗ[F] (Fin n → F) :=
    { toFun := fun e => Λ e *ᵥ incl w
      map_add' := fun a b => by simp only [map_add, add_mulVec]
      map_smul' := fun c a => by simp only [map_smul, smul_mulVec, RingHom.id_apply] }
  have hψmk : ∀ p : F[X], ψ (AdjoinRoot.mk _ p) = aeval (γ.map (algebraMap O F)) p *ᵥ incl w :=
    fun p => rfl
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hstd := (isLattice_latticeOf (1 : GL (Fin n) F)).span_eq_top
    rw [latticeOf_one] at hstd
    rw [← hstd, Submodule.span_le]
    intro x hx
    obtain ⟨u, rfl⟩ := (mem_standardLattice_iff' x).mp hx
    obtain ⟨q, rfl⟩ := hw u
    exact ⟨AdjoinRoot.mk _ (q.map (algebraMap O F)), by rw [hψmk, ← map_mulVec_incl, map_aeval]⟩
  have hmon : (genericPolynomial γ.charpoly).Monic := (Matrix.charpoly_monic γ).map _
  have : Module.Finite F (E γ.charpoly) := hmon.finite_adjoinRoot
  have hfin : Module.finrank F (E γ.charpoly) = Module.finrank F (Fin n → F) := by
    rw [Module.finrank_fin_fun, (AdjoinRoot.powerBasis' hmon).finrank,
      AdjoinRoot.powerBasis'_dim, (Matrix.charpoly_monic γ).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hinj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  refine ⟨(LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm, fun v => ?_⟩
  obtain ⟨e, rfl⟩ := hsurj v
  have key : γ.map (algebraMap O F) *ᵥ ψ e = ψ (AdjoinRoot.root _ * e) := by
    change γ.map (algebraMap O F) *ᵥ (Λ e *ᵥ incl w) = Λ (AdjoinRoot.root _ * e) *ᵥ incl w
    rw [map_mul, show Λ (AdjoinRoot.root _) = γ.map (algebraMap O F) from
      (hΛmk X).trans (aeval_X _), mulVec_mulVec]
  rw [key]
  erw [LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.ofBijective_symm_apply_apply]

end SpringerLattice

open SpringerLattice in
theorem springerLattice : SpringerLatticeStatement.{u} := by
  intro K _ n γ hγ
  exact ⟨exists_intertwines hγ, fun φ hφ => ⟨fun g => springerPoints_iff_isBLattice hφ g,
    fun L hL => exists_transportLattice_eq φ L hL.1, fun g => regular_iff_orderMultiple hφ g⟩⟩

end Langlands.Ngo.LinearSpringer
