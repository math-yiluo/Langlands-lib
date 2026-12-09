import Langlands.HarmonicAnalysis.EulerPoincare.EulerPoincareFunction
import Langlands.HarmonicAnalysis.EulerPoincare.TorusDegree
import Langlands.Algebra.DivisionIntegralStableLattice
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticGermRay

/-! # Euler–Poincaré functions on the Lie algebras of the inner forms of `GL_n`

This module proves `LieAlgebraEulerPoincareFunctionStatement`: on every central simple algebra
`B ≅ M_m(D)` of reduced degree `n` over a nonarchimedean local field `F` of characteristic zero,
the function `eulerPoincareFunction F D μ e` (for the reduced-trace Haar measure `μ` on `Bˣ`) has
value `(-1)^{m-1} K` at `0`, and orbital integral `1 / vol(Tˣ / Fˣ)` at every regular elliptic
element of the form `s Y` with `s Y` integral.
-/

noncomputable section

open MeasureTheory Langlands.CentralSimple Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.CentralDivision
open ValuativeRel
open scoped NNReal ENNReal

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace subgroupBorelSpace

section DivisionAlgebra

variable {F D B : Type u} [Field F] [DivisionRing D] [Algebra F D] [Ring B] [Algebra F B]
  {m : ℕ}

/-- A nontrivial algebra isomorphic to `M_m(D)` has `m > 0`. -/
theorem pos_of_algEquiv_matrix [Nontrivial B] (e : B ≃ₐ[F] Matrix (Fin m) (Fin m) D) :
    0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (e.injective (Subsingleton.elim (e 0) (e 1))) zero_ne_one
  · exact hm

/-- If `B ≅ M_m(D)` with `m > 0` is finite-dimensional over `F`, so is `D`. -/
theorem finiteDimensional_of_algEquiv_matrix [FiniteDimensional F B] (hm : 0 < m)
    (e : B ≃ₐ[F] Matrix (Fin m) (Fin m) D) : FiniteDimensional F D := by
  have : FiniteDimensional F (Matrix (Fin m) (Fin m) D) :=
    LinearEquiv.finiteDimensional e.toLinearEquiv
  refine FiniteDimensional.of_injective (Matrix.scalarAlgHom (Fin m) F).toLinearMap ?_
  intro x y hxy
  have := congrFun (congrFun hxy ⟨0, hm⟩) ⟨0, hm⟩
  simpa using this

/-- If `B ≅ M_m(D)` with `m > 0` is central over `F`, so is `D`. -/
theorem isCentral_of_algEquiv_matrix [Algebra.IsCentral F B] (hm : 0 < m)
    (e : B ≃ₐ[F] Matrix (Fin m) (Fin m) D) : Algebra.IsCentral F D := by
  have : Algebra.IsCentral F (Matrix (Fin m) (Fin m) D) := Algebra.IsCentral.of_algEquiv _ _ _ e
  refine ⟨fun x hx => ?_⟩
  have hsx : Matrix.scalarAlgHom (Fin m) F x ∈ Subalgebra.center F (Matrix (Fin m) (Fin m) D) := by
    rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
    exact Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff F).mp hsx
  refine Algebra.mem_bot.mpr ⟨a, ?_⟩
  have := congrFun (congrFun ha ⟨0, hm⟩) ⟨0, hm⟩
  simpa [Matrix.algebraMap_matrix_apply] using this.symm

end DivisionAlgebra

/-- **Euler–Poincaré functions on the Lie algebras of the inner forms of `GL_n`.** -/
theorem lieAlgebraEulerPoincareFunction : LieAlgebraEulerPoincareFunctionStatement.{u} := by
  intro F _ _ _ _ _ ψ n hn
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  refine ⟨(eulerPoincareConstant (Nat.card 𝓀[F]) (additiveConductorExp ψ) n : ℂ),
    Complex.ofReal_ne_zero.mpr (eulerPoincareConstant_ne_zero hq _ hn), fun hψ => ?_, ?_⟩
  · rw [additiveConductorExp_eq_zero ψ hψ, eulerPoincareConstant_zero]
    push_cast
    rfl
  intro B _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  have : ContinuousSMul F B := IsModuleTopology.toContinuousSMul F B
  intro m D _ _ ⟨e⟩ hBn
  have hm : 0 < m := pos_of_algEquiv_matrix e
  have : FiniteDimensional F D := finiteDimensional_of_algEquiv_matrix hm e
  have : Algebra.IsCentral F D := isCentral_of_algEquiv_matrix hm e
  let : TopologicalSpace D := moduleTopology F D
  have : IsModuleTopology F D := ⟨rfl⟩
  have hnd : n = m * reducedDegree F D := hBn ▸ reducedDegree_eq_of_algEquiv e
  have : LocallyCompactSpace Bˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).locallyCompactSpace
  have := reducedTraceUnitHaar_isHaarMeasure F B ψ
  refine ⟨eulerPoincareFunction F D (reducedTraceUnitHaar F B ψ) e, ?_, ?_⟩
  · rw [eulerPoincareFunction_zero_eq ψ e hm, hnd]
  intro T _ _ _ _ _ _ _ hTn iB b hb μT _ Y C μC _ _ ν hν hmap hY s hint
  -- the degree on `Bˣ` and on the torus
  set φ := algUnitsEquiv F D e
  have hφ : Continuous φ := continuous_algUnitsEquiv e
  have hdeg : Continuous fun g => matDeg F D m (φ g) :=
    (isLocallyConstant_matDeg_comp F D hm φ hφ).continuous
  set ι : Tˣ →* Bˣ := Units.map iB.toMonoidHom with hιdef
  have hι : Continuous ι :=
    Continuous.units_map _ (IsModuleTopology.continuous_of_linearMap iB.toLinearMap)
  have hTdim : Module.finrank F T = m * reducedDegree F D := hTn.trans hnd
  have hdegι : ∀ τ : Tˣ, matDeg F D m (φ (ι τ)) = ordK F (Algebra.norm F (τ : T)) := fun τ =>
    matDeg_units_map_algHom hm (e.toAlgHom.comp iB) hTdim τ
  have hNne : ∀ τ : Tˣ, Algebra.norm F (τ : T) ≠ 0 := fun τ =>
    (Algebra.norm_ne_zero_iff).mpr τ.ne_zero
  have hmulN : ∀ a b : Tˣ, ordK F (Algebra.norm F ((a * b : Tˣ) : T)) =
      ordK F (Algebra.norm F (a : T)) + ordK F (Algebra.norm F (b : T)) := fun a b => by
    rw [Units.val_mul, map_mul, ordK_mul (hNne a) (hNne b)]
  let a₀ : Fˣ := Units.mk0 (baseUniformizer F D) baseUniformizer_ne_zero
  have hψa : ordK F (Algebra.norm F ((Units.map (algebraMap F T : F →* T) a₀ : Tˣ) : T)) =
      n := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, Algebra.norm_algebraMap, ordK_pow a₀.ne_zero,
      Units.val_mk0, ordK_baseUniformizer, mul_one, hTn]
  obtain ⟨h, hh, hdvdT, τ₁, hτ₁⟩ := exists_pos_generator
    (fun τ : Tˣ => ordK F (Algebra.norm F (τ : T))) hmulN
    (g₀ := Units.map (algebraMap F T : F →* T) a₀) (by rw [hψa]; exact_mod_cast hn)
  have hhn : h ∣ n := by
    have := hdvdT (Units.map (algebraMap F T : F →* T) a₀)
    rw [hψa] at this
    exact_mod_cast this
  -- the centralizer is the image of `Tˣ`
  have hdimB : Module.finrank F B = Module.finrank F T ^ 2 := by
    rw [CentralSimple.finrank_eq_reducedDegree_mul_self F B, hBn, hTn, sq]
  set Ψ := maximalSubfieldUnitCentralizer hdimB iB b hb
  have hmemC : ∀ τ : Tˣ, ι τ ∈ C := fun τ => (Ψ τ).2
  have hsurj : ∀ c ∈ C, ∃ τ : Tˣ, ι τ = c := fun c hc => by
    obtain ⟨τ, hτ⟩ := Ψ.surjective ⟨c, hc⟩
    exact ⟨τ, congrArg Subtype.val hτ⟩
  have hdvd : ∀ c ∈ C, (h : ℤ) ∣ matDeg F D m (φ c) := fun c hc => by
    obtain ⟨τ, rfl⟩ := hsurj c hc
    rw [hdegι]
    exact hdvdT τ
  have hdeg₁ : matDeg F D m (φ (ι τ₁)) = h := by rw [hdegι]; exact hτ₁
  have hC₀set : {c : Bˣ | c ∈ C ∧ matDeg F D m (φ c) = 0} = ι '' (normOneUnits F T : Set Tˣ) := by
    ext c
    constructor
    · rintro ⟨hc, hc0⟩
      obtain ⟨τ, rfl⟩ := hsurj c hc
      exact ⟨τ, mem_normOneUnits_iff.mpr (by rw [← hdegι]; exact hc0), rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hmemC τ, by rw [hdegι]; exact mem_normOneUnits_iff.mp hτ⟩
  have hC₀ : IsCompact {c : Bˣ | c ∈ C ∧ matDeg F D m (φ c) = 0} := by
    rw [hC₀set]
    exact (isCompact_normOneUnits F T).image hι
  -- `e (s Y)` stabilizes a lattice
  have hsb : IsIntegral F ((s : F) • b) := IsIntegral.of_finite F _
  have hne : ∃ L, IsLattice F D m L ∧ latMap m (e (s • Y)) L ≤ L := by
    refine exists_isLattice_latMap_le hm _ (minpoly.monic hsb)
      (fun i => (Valuation.mem_integer_iff _ _).mp (hint i)) ?_
    have : e (s • Y) = (e.toAlgHom.comp iB) ((s : F) • b) := by
      change e ((s : F) • iB b) = e (iB ((s : F) • b))
      simp only [map_smul]
    rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  -- the orbital integral
  have key := measureReal_mul_integral_orbitalIntegrand_eulerPoincareFunction
    (reducedTraceUnitHaar F B ψ) hm e μC ν hν (isClosedEmbedding_orbitalPoint_algHom iB b)
    (h := (h : ℤ)) (by exact_mod_cast hh) hdvd (hmemC τ₁) hdeg₁ hC₀ s hne
  -- the degree-zero part of the centralizer has the volume of the norm-one units
  have hS : MeasurableSet {g : Bˣ | matDeg F D m (φ g) = 0} :=
    ((isOpen_discrete ({0} : Set ℤ)).preimage hdeg).measurableSet
  have hμ : μC {x : C | matDeg F D m (φ x) = 0} = μT (normOneUnits F T) := by
    have h1 : μC {x : C | matDeg F D m (φ x) = 0} =
        μC.map Subtype.val {g : Bˣ | matDeg F D m (φ g) = 0} := by
      rw [Measure.map_apply measurable_subtype_coe hS]
      rfl
    rw [h1, hmap, Measure.map_apply hι.measurable hS]
    congr 1
    ext τ
    change matDeg F D m (φ (ι τ)) = 0 ↔ τ ∈ normOneUnits F T
    rw [hdegι, mem_normOneUnits_iff]
  rw [measureReal_def, hμ, ← hnd] at key
  rw [orbitalDistribution_apply, ellipticTorusCentralVolume,
    index_range_sup_normOneUnits (D := D) hh hdvdT hτ₁, hTn, Nat.cast_div hhn (by positivity)]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast at key ⊢
  field_simp at key ⊢
  linear_combination key
