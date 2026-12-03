import Langlands.BaseChange.CyclicInductionRegularFactor
import Langlands.BaseChange.RegularTransferCharts
import Langlands.BaseChange.WeightedRegularOrbitalCharts
import Langlands.LocalField.FiniteExtensionModuleTopology
import Mathlib.RingTheory.Polynomial.GaussNorm

/-! # Coefficient parameters for regular cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open _root_.Polynomial Set _root_.Topology

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {d m : ℕ} (b : Module.Basis (Fin d) F E)
local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E
local notation "ι" => restrictionEmbedding b m

/-- The coefficient map for restriction of scalars, obtained by applying restriction
of scalars to the companion matrix of the monic input polynomial. -/
def restrictionCoefficients (a : Fin m → E) : Fin (m * d) → F :=
  fun i => (restrictionMatrixAlgHom b m
    (charpolyActionMatrix m (polynomialOfCoefficients a))).charpoly.coeff i

private theorem coeff_polynomialOfCoefficients_fin {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (i : Fin n) : (polynomialOfCoefficients a).coeff (i : ℕ) = a i := by
  simp [polynomialOfCoefficients, coeff_X_pow, finsetSum_coeff,
    i.isLt.ne, Fin.val_inj]

private theorem polynomialOfCoefficients_matrix {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    polynomialOfCoefficients (fun i : Fin n => A.charpoly.coeff i) = A.charpoly := by
  conv_rhs => rw [A.charpoly_monic.as_sum, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  unfold polynomialOfCoefficients
  exact congrArg (X ^ n + ·)
    (Fin.sum_univ_eq_sum_range (fun i : ℕ => C (A.charpoly.coeff i) * X ^ i) n)

theorem polynomialOfCoefficients_restrictionCoefficients (a : Fin m → E) :
    polynomialOfCoefficients (restrictionCoefficients b a) =
      (restrictionMatrixAlgHom b m (charpolyActionMatrix m (polynomialOfCoefficients a))).charpoly :=
  polynomialOfCoefficients_matrix _

variable {σ : E ≃ₐ[F] E}

/-- The coefficients of the restricted group element depend only on its extension
characteristic polynomial. -/
theorem restrictionCoefficients_coefficients (hσ : IsCyclicAlgebra σ d) (γ : H) :
    restrictionCoefficients b (coefficients γ) = coefficients (ι γ) := by
  let A := charpolyActionMatrix m (polynomialOfCoefficients (coefficients γ))
  have hA := polynomialOfCoefficients_isMonicOfDegree (coefficients γ)
  have hpoly : A.charpoly = γ.val.charpoly :=
    (charpoly_charpolyActionMatrix _ hA.monic hA.natDegree_eq).trans
      (polynomialOfCoefficients_coefficients γ)
  have heq : (restrictionMatrixAlgHom b m A).charpoly =
      (restrictionMatrixAlgHom b m γ.val).charpoly := by
    apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
    rw [charpoly_restrictionMatrixAlgHom hσ, charpoly_restrictionMatrixAlgHom hσ]
    refine Finset.prod_congr rfl fun i _ => ?_
    let f : E →+* E := (σ ^ (i : ℕ) : E ≃ₐ[F] E)
    exact (Matrix.charpoly_map A f).trans
      ((congrArg (fun p : E[X] => p.map f) hpoly).trans (Matrix.charpoly_map γ.val f).symm)
  funext i
  exact congrArg (fun p : F[X] => p.coeff i) heq

/-- A coefficient tuple whose restriction belongs to an invertible regular class
has an invertible representative regular after restriction. -/
theorem exists_restriction_of_regularCoefficients [FiniteDimensional F E]
    {a : Fin m → E} {r : G} (hr : IsRegularSemisimple r)
    (ha : restrictionCoefficients b a = coefficients r) :
    ∃ γ : regularRestrictionLocus (m := m) b, coefficients γ.val = a := by
  let A := charpolyActionMatrix m (polynomialOfCoefficients a)
  have hA := polynomialOfCoefficients_isMonicOfDegree a
  have hApoly : A.charpoly = polynomialOfCoefficients a :=
    charpoly_charpolyActionMatrix _ hA.monic hA.natDegree_eq
  have hGpoly : (restrictionMatrixAlgHom b m A).charpoly = r.val.charpoly := by
    rw [← polynomialOfCoefficients_restrictionCoefficients b a, ha,
      polynomialOfCoefficients_coefficients]
  have hdet : (restrictionMatrixAlgHom b m A).det = Algebra.norm F A.det := by
    rw [restrictionMatrixAlgHom_eq_toMatrix]
    change (LinearMap.toMatrix _ _ ((Matrix.toLin' A).restrictScalars F)).det = _
    rw [LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  have hnorm : Algebra.norm F A.det ≠ 0 := by
    rw [← hdet, Matrix.det_eq_sign_charpoly_coeff, hGpoly, ← Matrix.det_eq_sign_charpoly_coeff]
    exact Matrix.GeneralLinearGroup.det_ne_zero r
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff.mp hnorm))
  let γ : H := hunit.unit
  have hγ : γ.val = A := hunit.unit_spec
  have hreg : IsRegularSemisimple (ι γ) := by
    change (restrictionMatrixAlgHom b m γ.val).charpoly.Separable
    rwa [hγ, hGpoly]
  refine ⟨⟨γ, hreg⟩, ?_⟩
  funext i
  change γ.val.charpoly.coeff i = a i
  rw [hγ, hApoly, coeff_polynomialOfCoefficients_fin]

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [FiniteDimensional F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]

omit [FiniteDimensional F E] in
theorem continuous_restrictionCoefficients :
    Continuous (restrictionCoefficients (m := m) b) := by
  let : IsModuleTopology F (Matrix (Fin m) (Fin m) E) :=
    inferInstanceAs (IsModuleTopology F (Fin m → Fin m → E))
  let : IsModuleTopology F (Matrix (Fin (m * d)) (Fin (m * d)) F) :=
    inferInstanceAs (IsModuleTopology F (Fin (m * d) → Fin (m * d) → F))
  exact continuous_pi fun i => (continuous_matrix_charpoly_coeff (i : ℕ)).comp
    ((IsModuleTopology.continuous_of_linearMap (restrictionMatrixAlgHom b m).toLinearMap).comp
      (continuous_charpolyActionMatrix m))

omit [IsTopologicalRing E] in
/-- Compact sets of base coefficients have compact inverse images. Monic factors
have Gauss norm at most that of the restricted characteristic polynomial. -/
theorem isCompact_preimage_restrictionCoefficients (hσ : IsCyclicAlgebra σ d)
    {K : Set (Fin (m * d) → F)} (hK : IsCompact K) :
    IsCompact (restrictionCoefficients b ⁻¹' K) := by
  rw [← LocalField.FiniteExtension.spectralTopology_eq F E]
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.normedAlgebra F E
  let := LocalField.FiniteExtension.ultrametric F E
  let : TopologicalSpace E :=
    (LocalField.FiniteExtension.normedField F E).toNormedField.toUniformSpace.toTopologicalSpace
  let : IsTopologicalRing E := inferInstance
  let : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  let : ProperSpace E := FiniteDimensional.proper F E
  let v : AbsoluteValue E ℝ := NormedField.toAbsoluteValue E
  have hv : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage (continuous_restrictionCoefficients b), ?_⟩
  let extCoeff (z : Fin (m * d) → F) : Fin (m * d) → E := fun i => algebraMap F E (z i)
  have hext : Continuous extCoeff := continuous_pi fun i =>
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)).comp (continuous_apply i)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hK.image hext).isBounded
  refine isBounded_iff_forall_norm_le.mpr ⟨max 1 M, fun a ha => ?_⟩
  have hpos : 0 ≤ max (1 : ℝ) M := zero_le_one.trans (le_max_left _ _)
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  let p := polynomialOfCoefficients a
  let A := charpolyActionMatrix m p
  let q := (restrictionMatrixAlgHom b m A).charpoly.map (algebraMap F E)
  have hAm := polynomialOfCoefficients_isMonicOfDegree a
  have hp : p.Monic := hAm.monic
  have hA : A.charpoly = p := charpoly_charpolyActionMatrix _ hp hAm.natDegree_eq
  have hq : q.Monic := (Matrix.charpoly_monic _).map _
  have hqdeg : q.natDegree = m * d := by
    simp [q, Matrix.charpoly_natDegree_eq_dim]
  have hpq : p ∣ q := by
    rw [show q = ∏ j : Fin d, (A.map ((σ ^ (j : ℕ)) : E ≃ₐ[F] E)).charpoly from
      charpoly_restrictionMatrixAlgHom hσ b A]
    let j₀ : Fin d := ⟨0, hσ.pos⟩
    have hd := Finset.dvd_prod_of_mem
      (fun j : Fin d => (A.map ((σ ^ (j : ℕ)) : E ≃ₐ[F] E)).charpoly) (Finset.mem_univ j₀)
    change (A.map ((σ ^ (0 : ℕ)) : E ≃ₐ[F] E)).charpoly ∣ _ at hd
    have hmap : A.map ((σ ^ (0 : ℕ)) : E ≃ₐ[F] E) = A := by ext i j : 1; simp
    rwa [hmap, hA] at hd
  have hqBound : q.gaussNorm v 1 ≤ max 1 M := by
    obtain ⟨j, hj⟩ := q.exists_eq_gaussNorm v 1
    rw [hj, one_pow, mul_one]
    change ‖q.coeff j‖ ≤ max 1 M
    rcases lt_trichotomy j (m * d) with hjlt | rfl | hjgt
    · have hcoeff : q.coeff j = extCoeff (restrictionCoefficients b a) ⟨j, hjlt⟩ :=
        Polynomial.coeff_map _ _
      rw [hcoeff]
      exact (norm_le_pi_norm _ _).trans ((hM _ (mem_image_of_mem extCoeff ha)).trans (le_max_right _ _))
    · rw [← hqdeg, hq.coeff_natDegree, norm_one]
      exact le_max_left _ _
    · have hdeg : q.natDegree < j := by rwa [hqdeg]
      rw [coeff_eq_zero_of_natDegree_lt hdeg, norm_zero]
      exact hpos
  obtain ⟨s, hs⟩ := hpq
  have hsm : s.Monic := hp.of_mul_monic_left (hs ▸ hq)
  have hsn : 1 ≤ s.gaussNorm v 1 := by
    have h := s.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) s.natDegree
    simpa [hsm.coeff_natDegree, v] using h
  intro i
  calc
    ‖a i‖ = v (p.coeff i) := by rw [coeff_polynomialOfCoefficients_fin]; rfl
    _ ≤ p.gaussNorm v 1 := by simpa using p.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) i
    _ ≤ q.gaussNorm v 1 := by
      rw [hs, Polynomial.gaussNorm_mul hv (by norm_num : (0 : ℝ) < 1)]
      exact le_mul_of_one_le_right (p.gaussNorm_nonneg v zero_le_one) hsn
    _ ≤ max 1 M := hqBound

/-- A base-coefficient chart through a regular restricted class has a continuous
family of extension representatives, after conjugating its section by one fixed element. -/
theorem exists_restrictionRepresentativeOnChart (γ : regularRestrictionLocus (m := m) b)
    (c : RegularOrbitalChart (MonoidHom.id G)
      (fun r : {r : G | IsRegularSemisimple r} => coefficients r.val))
    (hγ : coefficients (ι γ.val) ∈ c.parameters) :
    ∃ x : G, ∃ t : c.parameters → regularRestrictionLocus (m := m) b,
      Continuous t ∧ ∀ z, ι (t z).val = x⁻¹ * (c.representative z).val * x := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := (finiteAlgebraTopology F E).1
  let r : {r : G | IsRegularSemisimple r} := ⟨ι γ.val, γ.property⟩
  let z₀ : c.parameters := ⟨coefficients r.val, hγ⟩
  obtain ⟨x, hx⟩ := c.exists_chart_mk r hγ
  have hx₀ : x⁻¹ * (c.representative z₀).val * x = ι γ.val := by
    have h := c.apply_mk z₀ x
    rw [hx] at h
    exact h.symm
  have hmem (z : c.parameters) :
      x⁻¹ * (c.representative z).val * x ∈ glCentralizer (ι γ.val) := by
    have hz : (c.representative z).val ∈ c.centralizer := by
      rw [← c.stabilizer z]
      change (c.representative z).val⁻¹ * (c.representative z).val * (c.representative z).val = _
      group
    rw [← c.stabilizer z₀] at hz
    change (c.representative z).val ∈ glCentralizer (c.representative z₀ : G) at hz
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hz
    rw [← hx₀, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    simpa only [MulAut.conj_apply, inv_inv] using
      ((show Commute (c.representative z).val (c.representative z₀).val from hz).map
        (MulAut.conj x⁻¹)).eq
  let s (z : c.parameters) : glCentralizer (ι γ.val) :=
    ⟨x⁻¹ * (c.representative z).val * x, hmem z⟩
  let e := restrictionCentralizerEquiv b γ.val γ.property
  let f (z : c.parameters) : H := (e.symm (s z)).val
  have hf (z : c.parameters) : ι (f z) = x⁻¹ * (c.representative z).val * x :=
    congrArg Subtype.val (e.apply_symm_apply (s z))
  have hreg (z : c.parameters) : IsRegularSemisimple (ι (f z)) := by
    rw [hf, isRegularSemisimple_conj_iff]
    exact (c.representative z).property
  have hs : Continuous s :=
    ((continuous_const.mul (continuous_subtype_val.comp c.continuous_representative)).mul
      continuous_const).subtype_mk _
  exact ⟨x, fun z => ⟨f z, hreg z⟩,
    (continuous_subtype_val.comp (e.symm.continuous.comp hs)).subtype_mk _, hf⟩

end Topology

end Langlands.BaseChange
