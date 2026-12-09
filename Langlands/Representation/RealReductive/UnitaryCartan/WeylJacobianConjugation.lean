import Langlands.Representation.RealReductive.UnitaryCartan.StableConjugation
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward

/-!
# The Weyl Jacobian under stable conjugation

Let `ι` be finite and `G = productUnitaryGroup ι n p` with Lie algebra `𝔤 = unitaryLie ι n p`, and
for `γ ∈ G` let `𝔤_γ` be the Lie algebra of its centralizer. For `u` commuting with `γ`, let
`D_γ(u)` be the real transverse determinant of the map induced by `1 - Ad(u⁻¹)` on `𝔤 / 𝔤_γ`
(the Library's `weylDenominator`). When `γ` is regular, its centralizer `H` is commutative, the
map `(Hx, u) ↦ x⁻¹ u x` on `H\G × H` is well defined, and `|D_γ(u)|` is its Jacobian factor for
compatible measures; this is the Weyl Jacobian. If `a` is a unit of `A = ι → M_n(ℂ)` with
`a γ a⁻¹` and `a u a⁻¹` in `G`, then `|D_{aγa⁻¹}(a u a⁻¹)| = |D_γ(u)|`; no regularity is needed
for this identity. The comparison uses conjugation on `A`, since an ambient unit need not
preserve `𝔤`.

The proof compares both sides with the determinant of `1 - Ad(u⁻¹)` on `A / K_γ`, where `K_γ`
is the commutant of `γ` in `A`, on which conjugation by `a` does act. The real vector space `A`
is `𝔤 ⊕ i𝔤` and `K_γ = 𝔤_γ ⊕ i𝔤_γ`, so this determinant is `D_γ(u)²`. Determinants on quotients
are computed through projections: if `q` projects onto `W` and `S` preserves `W`, then the map
induced by `S` on `V / W` has the determinant of `S (1 - q) + q`.
-/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.LinearLieGroup Matrix

noncomputable section

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The determinant of the map induced on `V / W` by an endomorphism `S` preserving `W`,
through a projection `q` onto `W`. -/
theorem det_mapQ_eq_det_add_proj (W : Submodule ℝ V) (S q : V →ₗ[ℝ] V) (hS : W ≤ W.comap S)
    (hqW : ∀ v, q v ∈ W) (hq : ∀ w ∈ W, q w = w) :
    LinearMap.det (W.mapQ W S hS) = LinearMap.det (S ∘ₗ (LinearMap.id - q) + q) := by
  have h := det_sliceMap W q (LinearMap.id - q) S hqW hq (fun w hw => by
    rw [LinearMap.sub_apply, LinearMap.id_apply, hq w hw, sub_self]) hS
  rw [h, sub_add_cancel, LinearMap.det_id, mul_one]

omit [FiniteDimensional ℝ V] in
/-- Every subspace has a projection onto it. -/
theorem exists_projection_onto (W : Submodule ℝ V) :
    ∃ q : V →ₗ[ℝ] V, (∀ v, q v ∈ W) ∧ ∀ w ∈ W, q w = w := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  exact ⟨W.subtype ∘ₗ W.projectionOnto W' hW', fun v => (W.projectionOnto W' hW' v).2,
    fun w hw => congrArg Subtype.val (Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩)⟩

end LinearAlgebra

section Unitary

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "σ" => productUnitaryInvolution ι n p
local notation "𝔤" => unitaryLie ι n p

omit [Fintype ι] in
/-- The signature adjoint is conjugate-linear. -/
theorem productUnitaryInvolution_complex_smul (c : ℂ) (X : A) : σ (c • X) = star c • σ X := by
  funext i
  change signatureMatrix n (p i) * (c • X i)ᴴ * signatureMatrix n (p i) =
    star c • (signatureMatrix n (p i) * (X i)ᴴ * signatureMatrix n (p i))
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype ι] in
theorem productUnitaryInvolution_sub (X Y : A) : σ (X - Y) = σ X - σ Y :=
  (σ).linear.map_sub X Y

/-- Conjugation `X ↦ a X a⁻¹` by a unit, as a real-linear map. -/
def unitConj (a : Aˣ) : A →ₗ[ℝ] A where
  toFun X := (a : A) * X * ((a⁻¹ : Aˣ) : A)
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' r X := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

omit [Fintype ι] in
@[simp] theorem unitConj_apply (a : Aˣ) (X : A) :
    unitConj a X = (a : A) * X * ((a⁻¹ : Aˣ) : A) := rfl

/-- Conjugation by a unit, as a real-linear automorphism. -/
def unitConjEquiv (a : Aˣ) : A ≃ₗ[ℝ] A :=
  LinearEquiv.ofLinearMap (unitConj a) (unitConj a⁻¹)
    (LinearMap.ext fun X => by
      simp only [LinearMap.comp_apply, unitConj_apply, inv_inv, LinearMap.id_apply, ← mul_assoc,
        Units.mul_inv, one_mul]
      rw [mul_assoc, Units.mul_inv, mul_one])
    (LinearMap.ext fun X => by
      simp only [LinearMap.comp_apply, unitConj_apply, inv_inv, LinearMap.id_apply, ← mul_assoc,
        Units.inv_mul, one_mul]
      rw [mul_assoc, Units.inv_mul, mul_one])

omit [Fintype ι] in
@[simp] theorem unitConjEquiv_apply (a : Aˣ) (X : A) : unitConjEquiv a X = unitConj a X := rfl

omit [Fintype ι] in
@[simp] theorem unitConjEquiv_symm_apply (a : Aˣ) (X : A) :
    (unitConjEquiv a).symm X = unitConj a⁻¹ X := rfl

/-- The commutant of `γ` in `A`, as a real subspace. -/
def commutantSubmodule (γ : A) : Submodule ℝ A where
  carrier := {X | Commute X γ}
  add_mem' hX hY := Commute.add_left hX hY
  zero_mem' := Commute.zero_left γ
  smul_mem' r _ hX := Commute.smul_left hX r

omit [Fintype ι] in
theorem mem_commutantSubmodule {γ X : A} : X ∈ commutantSubmodule γ ↔ Commute X γ := Iff.rfl

/-- Multiplication by `i`, as a real-linear map. -/
def imagMul : A →ₗ[ℝ] A where
  toFun X := Complex.I • X
  map_add' X Y := smul_add _ X Y
  map_smul' r X := by rw [RingHom.id_apply]; exact smul_comm _ _ _

/-- The real-linear map `(X, Y) ↦ X + iY` from `𝔤 × 𝔤` to `A`. -/
def realSplit : (𝔤 × 𝔤) →ₗ[ℝ] A := (unitaryLie ι n p).subtype.coprod
  (imagMul ∘ₗ (unitaryLie ι n p).subtype)

omit [Fintype ι] in
theorem realSplit_apply (z : 𝔤 × 𝔤) :
    realSplit z = (z.1 : A) + Complex.I • (z.2 : A) := rfl

omit [Fintype ι] in
theorem involution_imag_smul_of_mem {Y : A} (hY : Y ∈ 𝔤) : σ (Complex.I • Y) = Complex.I • Y := by
  rw [productUnitaryInvolution_complex_smul, (mem_unitaryLie_iff Y).1 hY, Complex.star_def,
    Complex.conj_I, neg_smul_neg]

omit [Fintype ι] in
/-- `A = 𝔤 ⊕ i𝔤`. -/
theorem realSplit_bijective : Function.Bijective (realSplit (ι := ι) (n := n) (p := p)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨X, Y⟩ h
    rw [realSplit_apply] at h
    have hX := (mem_unitaryLie_iff (X : A)).1 X.2
    have h2 : σ ((X : A) + Complex.I • (Y : A)) = 0 := by
      rw [h]
      exact (σ).apply_zero
    rw [AlgebraInvolution.apply_add, involution_imag_smul_of_mem Y.2, hX] at h2
    have hIY : Complex.I • (Y : A) = -(X : A) := eq_neg_of_add_eq_zero_right h
    rw [hIY, ← neg_add, neg_eq_zero, ← two_smul ℝ] at h2
    have hX0 : (X : A) = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [hX0, neg_zero] at hIY
    have hY0 : (Y : A) = 0 := (smul_eq_zero.1 hIY).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hX0) (Subtype.ext hY0)
  · intro Z
    have hstar1 : star (1 / 2 : ℂ) = 1 / 2 := by
      apply Complex.ext <;> simp
    have hstar2 : star (-(Complex.I / 2)) = Complex.I / 2 := by
      apply Complex.ext <;> simp; norm_num
    refine ⟨(⟨(1 / 2 : ℂ) • (Z - σ Z), ?_⟩, ⟨(-(Complex.I / 2)) • (Z + σ Z), ?_⟩), ?_⟩
    · rw [mem_unitaryLie_iff, productUnitaryInvolution_complex_smul, hstar1,
        productUnitaryInvolution_sub, AlgebraInvolution.apply_apply, ← smul_neg, neg_sub]
    · rw [mem_unitaryLie_iff, productUnitaryInvolution_complex_smul, hstar2,
        AlgebraInvolution.apply_add, AlgebraInvolution.apply_apply, ← neg_smul, neg_neg,
        add_comm]
    · rw [realSplit_apply]
      simp only
      rw [smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by
        ring_nf
        rw [Complex.I_sq]
        ring]
      module

/-- `A = 𝔤 ⊕ i𝔤`, as a real-linear equivalence. -/
def realSplitEquiv : (𝔤 × 𝔤) ≃ₗ[ℝ] A :=
  LinearEquiv.ofBijective realSplit realSplit_bijective

omit [Fintype ι] in
@[simp] theorem realSplitEquiv_apply (z : 𝔤 × 𝔤) : realSplitEquiv z = realSplit z := rfl

omit [Fintype ι] in
/-- For `γ ∈ G`, the commutant of `γ` in `A` is `𝔤_γ ⊕ i𝔤_γ`. -/
theorem realSplit_mem_commutant_iff (γ : G) (z : 𝔤 × 𝔤) :
    realSplit z ∈ commutantSubmodule (unitaryMatrices ι n p γ) ↔
      z.1 ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ) ∧
        z.2 ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ) := by
  obtain ⟨X, Y⟩ := z
  rw [mem_commutantSubmodule, realSplit_apply, mem_unitaryCentralizerLie_iff,
    mem_unitaryCentralizerLie_iff]
  set g : A := unitaryMatrices ι n p γ
  constructor
  · intro h
    -- `σ` maps the commutant of `γ` to itself, since `σ(γ) = γ⁻¹`
    have hσγ : σ g = (((γ : Aˣ)⁻¹ : Aˣ) : A) :=
      congrArg Units.val (units_eq_inv_of_mem_unitary (σ) γ.2)
    have hσ : Commute (σ ((X : A) + Complex.I • (Y : A))) g := by
      have h1 : Commute (σ ((X : A) + Complex.I • (Y : A))) (σ g) := by
        unfold Commute SemiconjBy
        rw [← AlgebraInvolution.apply_mul, ← AlgebraInvolution.apply_mul, h.eq]
      rw [hσγ] at h1
      have h2 := h1.units_inv_right
      rwa [inv_inv] at h2
    rw [AlgebraInvolution.apply_add, involution_imag_smul_of_mem Y.2,
      (mem_unitaryLie_iff (X : A)).1 X.2] at hσ
    have hXX : Commute ((2 : ℝ) • (X : A)) g := by
      have h3 := h.sub_left hσ
      rwa [show (X : A) + Complex.I • (Y : A) - (-(X : A) + Complex.I • (Y : A)) =
        (2 : ℝ) • (X : A) by rw [two_smul]; abel] at h3
    have hX : Commute (X : A) g := by
      have h4 := hXX.smul_left (1 / 2 : ℝ)
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h4
    refine ⟨hX, ?_⟩
    have hIY : Commute (Complex.I • (Y : A)) g := by
      have h5 := h.sub_left hX
      rwa [add_sub_cancel_left] at h5
    have h6 := hIY.smul_left (-Complex.I)
    rwa [smul_smul, show -Complex.I * Complex.I = 1 by
      rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul] at h6
  · rintro ⟨hX, hY⟩
    exact hX.add_left (hY.smul_left Complex.I)

/-- The map `1 - Ad(v⁻¹)`, that is `X ↦ X - v⁻¹ X v`, on `A`. -/
def unitTransverseMap (v : Aˣ) : A →ₗ[ℝ] A := LinearMap.id - unitConj v⁻¹

omit [Fintype ι] in
theorem unitTransverseMap_apply (v : Aˣ) (X : A) :
    unitTransverseMap v X = X - ((v⁻¹ : Aˣ) : A) * X * (v : A) := by
  simp [unitTransverseMap]

omit [Fintype ι] in
/-- Conjugation by a unit commuting with `γ` preserves the commutant of `γ`. -/
theorem unitConj_mem_commutant {γ : A} {b : Aˣ} (hb : Commute (b : A) γ) {X : A}
    (hX : Commute X γ) : Commute (unitConj b X) γ := by
  have hb' : Commute (((b⁻¹ : Aˣ)) : A) γ := by
    have := hb.units_inv_left
    exact this
  exact (hb.mul_left hX).mul_left hb'

omit [Fintype ι] in
theorem le_comap_unitTransverseMap {γ : A} {u : Aˣ} (hu : Commute (u : A) γ) :
    commutantSubmodule γ ≤ (commutantSubmodule γ).comap (unitTransverseMap u) := by
  intro X hX
  rw [Submodule.mem_comap, mem_commutantSubmodule, unitTransverseMap, LinearMap.sub_apply,
    LinearMap.id_apply]
  have hu' : Commute (((u⁻¹ : Aˣ)) : A) γ := hu.units_inv_left
  exact Commute.sub_left hX (unitConj_mem_commutant hu' hX)

theorem adjoint_inv_val (u : G) (X : 𝔤) :
    (((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹ X : 𝔤) : A) =
      unitConj ((u : Aˣ)⁻¹) (X : A) := rfl

theorem le_comap_transverse {γ u : G} (hu : u ∈ pointCentralizer ι n p γ) :
    unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ) ≤
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)).comap
        (LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap) := by
  intro Y hY
  rw [Submodule.mem_comap, mem_unitaryCentralizerLie_iff]
  rw [mem_unitaryCentralizerLie_iff] at hY
  have hu' : Commute (unitaryMatrices ι n p u) (unitaryMatrices ι n p γ) :=
    mem_pointCentralizer_iff_commute.1 hu
  have h := (le_comap_unitTransverseMap (γ := unitaryMatrices ι n p γ) (u := (u : Aˣ)) hu') hY
  rw [Submodule.mem_comap, mem_commutantSubmodule, unitTransverseMap, LinearMap.sub_apply,
    LinearMap.id_apply] at h
  simpa only [LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub,
    LinearEquiv.coe_toLinearMap, adjoint_inv_val] using h

/-- `1 - Ad(u⁻¹)` on `A = 𝔤 ⊕ i𝔤` acts factorwise. -/
theorem realSplit_transverse (u : G) (z : 𝔤 × 𝔤) :
    realSplit ((LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap).prodMap
      (LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap) z) =
      unitTransverseMap (u : Aˣ) (realSplit z) := by
  rw [realSplit_apply, realSplit_apply, unitTransverseMap_apply]
  simp only [LinearMap.prodMap_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Submodule.coe_sub, LinearEquiv.coe_toLinearMap, adjoint_inv_val, unitConj_apply, inv_inv]
  rw [smul_sub, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

/-- For `u` in the centralizer of `γ ∈ G`, the square of the determinant of `1 - Ad(u⁻¹)` on
`𝔤 / 𝔤_γ` is the determinant of `1 - Ad(u⁻¹)` on `A / K_γ`. -/
theorem det_mapQ_transverse_sq {γ u : G} (hu : u ∈ pointCentralizer ι n p γ) :
    LinearMap.det ((unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)).mapQ
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ))
      (LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap)
      (le_comap_transverse hu)) ^ 2 =
    LinearMap.det ((commutantSubmodule (unitaryMatrices ι n p γ)).mapQ
      (commutantSubmodule (unitaryMatrices ι n p γ)) (unitTransverseMap (u : Aˣ))
      (le_comap_unitTransverseMap (mem_pointCentralizer_iff_commute.1 hu))) := by
  set W := unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)
  set K := commutantSubmodule (unitaryMatrices ι n p γ)
  set T := LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap
  set e := realSplitEquiv (ι := ι) (n := n) (p := p)
  obtain ⟨q, hqW, hq⟩ := exists_projection_onto W
  obtain ⟨P, hPe⟩ : ∃ P : A →ₗ[ℝ] A, ∀ z, P (e z) = e (q.prodMap q z) :=
    ⟨(e : (𝔤 × 𝔤) →ₗ[ℝ] A) ∘ₗ q.prodMap q ∘ₗ (e.symm : A →ₗ[ℝ] (𝔤 × 𝔤)), fun z => by simp⟩
  have hmem : ∀ z, e z ∈ K ↔ z.1 ∈ W ∧ z.2 ∈ W := fun z => realSplit_mem_commutant_iff γ z
  have hPK : ∀ v, P v ∈ K := by
    intro v
    obtain ⟨z, rfl⟩ := e.surjective v
    rw [hPe, hmem]
    exact ⟨hqW _, hqW _⟩
  have hP : ∀ k ∈ K, P k = k := by
    intro k hk
    obtain ⟨z, rfl⟩ := e.surjective k
    obtain ⟨h1, h2⟩ := (hmem z).1 hk
    rw [hPe, LinearMap.prodMap_apply, hq _ h1, hq _ h2]
  have hST : ∀ z, unitTransverseMap (u : Aˣ) (e z) = e (T.prodMap T z) := fun z =>
    (realSplit_transverse u z).symm
  set M := T ∘ₗ (LinearMap.id - q) + q
  have hconj : unitTransverseMap (u : Aˣ) ∘ₗ (LinearMap.id - P) + P =
      (e : (𝔤 × 𝔤) →ₗ[ℝ] A) ∘ₗ M.prodMap M ∘ₗ (e.symm : A →ₗ[ℝ] (𝔤 × 𝔤)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨z, rfl⟩ := e.surjective v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hPe, ← map_sub, hST, ← map_add]
    congr 1
  rw [det_mapQ_eq_det_add_proj W T q _ hqW hq, det_mapQ_eq_det_add_proj K _ P _ hPK hP, hconj,
    LinearMap.det_conj, LinearMap.det_prodMap, sq]

/-- Conjugation by a unit `a` carries `1 - Ad(u⁻¹)` on `A / K_γ` to `1 - Ad(v⁻¹)` on `A / K_δ`
when `δ = a γ a⁻¹` and `v = a u a⁻¹`, so their determinants agree. -/
theorem det_mapQ_unitTransverse_conj {γ δ : A} {u v a : Aˣ} (hu : Commute (u : A) γ)
    (hv : Commute (v : A) δ) (hδ : δ = (a : A) * γ * ((a⁻¹ : Aˣ) : A)) (hva : v = a * u * a⁻¹) :
    LinearMap.det ((commutantSubmodule δ).mapQ (commutantSubmodule δ) (unitTransverseMap v)
      (le_comap_unitTransverseMap hv)) =
    LinearMap.det ((commutantSubmodule γ).mapQ (commutantSubmodule γ) (unitTransverseMap u)
      (le_comap_unitTransverseMap hu)) := by
  set c := unitConjEquiv a
  obtain ⟨P, hPK, hP⟩ := exists_projection_onto (commutantSubmodule γ)
  have hcK : ∀ X, Commute X γ → Commute (c X) δ := by
    intro X hX
    rw [hδ, unitConjEquiv_apply, unitConj_apply]
    unfold Commute SemiconjBy
    calc (a : A) * X * ((a⁻¹ : Aˣ) : A) * ((a : A) * γ * ((a⁻¹ : Aˣ) : A))
        = (a : A) * (X * γ) * ((a⁻¹ : Aˣ) : A) := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = (a : A) * (γ * X) * ((a⁻¹ : Aˣ) : A) := by rw [hX.eq]
      _ = (a : A) * γ * ((a⁻¹ : Aˣ) : A) * ((a : A) * X * ((a⁻¹ : Aˣ) : A)) := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
  have hcK' : ∀ Y, Commute Y δ → Commute (c.symm Y) γ := by
    intro Y hY
    have hγ : γ = ((a⁻¹ : Aˣ) : A) * δ * (((a⁻¹)⁻¹ : Aˣ) : A) := by
      rw [hδ, inv_inv]
      simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    rw [unitConjEquiv_symm_apply, unitConj_apply]
    unfold Commute SemiconjBy at hY ⊢
    rw [hγ]
    simp only [inv_inv, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc Y δ, hY, mul_assoc]
  obtain ⟨P', hP'e⟩ : ∃ P' : A →ₗ[ℝ] A, ∀ X, P' X = c (P (c.symm X)) :=
    ⟨(c : A →ₗ[ℝ] A) ∘ₗ P ∘ₗ (c.symm : A →ₗ[ℝ] A), fun X => rfl⟩
  have hP'K : ∀ X, P' X ∈ commutantSubmodule δ := fun X => by
    rw [hP'e]
    exact hcK _ (hPK _)
  have hP' : ∀ Y ∈ commutantSubmodule δ, P' Y = Y := by
    intro Y hY
    rw [hP'e, hP _ (hcK' Y hY), LinearEquiv.apply_symm_apply]
  have hcS : ∀ X, unitTransverseMap v (c X) = c (unitTransverseMap u X) := by
    intro X
    rw [unitTransverseMap_apply, unitTransverseMap_apply, unitConjEquiv_apply, unitConj_apply,
      unitConjEquiv_apply, unitConj_apply, hva]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
    simp only [sub_mul, mul_sub, mul_assoc]
  have hconj : unitTransverseMap v ∘ₗ (LinearMap.id - P') + P' =
      (c : A →ₗ[ℝ] A) ∘ₗ (unitTransverseMap u ∘ₗ (LinearMap.id - P) + P) ∘ₗ
        (c.symm : A →ₗ[ℝ] A) := by
    apply LinearMap.ext
    intro Y
    obtain ⟨X, rfl⟩ := c.surjective Y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hP'e]
    rw [← map_sub, hcS, ← map_add]
  rw [det_mapQ_eq_det_add_proj _ _ P' _ hP'K hP', det_mapQ_eq_det_add_proj _ _ P _ hPK hP, hconj,
    LinearMap.det_conj]

/-- The absolute value of the transverse determinant `D_γ(u)` (the Weyl Jacobian when `γ` is
regular) is invariant under stable conjugation: if
`δ = a γ a⁻¹` and `v = a u a⁻¹` for a unit `a` of `A`, with `u` and `v` in the centralizers of
`γ` and `δ` in `G`, then `|D_δ(v)| = |D_γ(u)|`. -/
theorem abs_weylDenominator_conj {γ u δ v : G} (hu : u ∈ pointCentralizer ι n p γ)
    (hv : v ∈ pointCentralizer ι n p δ) (a : Aˣ) (hδ : (δ : Aˣ) = a * γ * a⁻¹)
    (hva : (v : Aˣ) = a * u * a⁻¹) :
    |(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
        (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) v| =
      |(isExpLieAlgebra_unitaryLie ι n p).weylDenominator
        (unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)) u| := by
  rw [← sq_eq_sq_iff_abs_eq_abs]
  unfold IsExpLieAlgebra.weylDenominator
  rw [transverseDet_eq _ _ (le_comap_transverse hv), transverseDet_eq _ _ (le_comap_transverse hu),
    det_mapQ_transverse_sq hu, det_mapQ_transverse_sq hv]
  refine det_mapQ_unitTransverse_conj (mem_pointCentralizer_iff_commute.1 hu)
    (mem_pointCentralizer_iff_commute.1 hv) ?_ hva
  change (((δ : Aˣ) : A)) = _
  rw [hδ, Units.val_mul, Units.val_mul]
  rfl

end Unitary

end

end Langlands.RealReductive
