import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Global.HeckeNormPower

/-! # Twisting adelic quasicharacters of the covered power center by Hecke characters of `det` -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

/-- The determinant of an invertible diagonal matrix is the product of its diagonal entries. -/
theorem det_diagonalMatrixUnits {R : Type*} [CommRing R] {r : ℕ} (t : Fin r → Rˣ) :
    Matrix.GeneralLinearGroup.det (GroupScheme.GeneralLinear.diagonalMatrixUnits R t) =
      ∏ k, t k := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.det_diagonal]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ)

local notation "M" => kpPowerCenterPreimage D c
local notation "p" => kpNumberFieldAdelicProjection D
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

/-- The idelic determinant `m ↦ det p(m)` on the covered power center. -/
def kpPowerCenterDeterminant : M →* Ideles K :=
  Matrix.GeneralLinearGroup.det.comp
    ((kpNumberFieldAdelicProjection D).comp (kpPowerCenterPreimage D c).subtype)

theorem kpPowerCenterDeterminant_apply (m : M) :
    kpPowerCenterDeterminant D c m = Matrix.GeneralLinearGroup.det (p m) :=
  rfl

theorem kpPowerCenterDeterminant_of_projection_eq {m : M} {t : Fin r → Ideles K}
    (ht : p m = diag t) : kpPowerCenterDeterminant D c m = ∏ k, t k := by
  rw [kpPowerCenterDeterminant_apply, ht, det_diagonalMatrixUnits]

/-- The twist `m ↦ ω(m) Ψ(det p(m))` of a character `ω` of the covered power center by a Hecke
character `Ψ` of the determinant. -/
def kpPowerCenterDeterminantTwist (Ψ : HeckeCharacter K) (ω : M →* ℂˣ) : M →* ℂˣ :=
  ω * Ψ.onIdeles.toMonoidHom.comp (kpPowerCenterDeterminant D c)

theorem kpPowerCenterDeterminantTwist_apply (Ψ : HeckeCharacter K) (ω : M →* ℂˣ) (m : M) :
    kpPowerCenterDeterminantTwist D c Ψ ω m = ω m * Ψ.onIdeles (kpPowerCenterDeterminant D c m) :=
  rfl

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- The idelic determinant is continuous for the topology of the adelic cover. -/
theorem continuous_kpPowerCenterDeterminant
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) :
    letI := D.adelicTopology
    Continuous (kpPowerCenterDeterminant D c) := by
  let _ := D.adelicTopology
  exact Matrix.GeneralLinearGroup.continuous_det.comp
    ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val)

/-- A twist by a Hecke character of the determinant preserves the continuity, genuineness and
rational-torus triviality of an inducing character. -/
theorem IsKPEisensteinCharacter.determinantTwist
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    {σ : RationalGL K r →* D.cocycle.Extension}
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) {ε : A →* ℂˣ} {ω : M →* ℂˣ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (Ψ : HeckeCharacter K) :
    IsKPEisensteinCharacter D c σ ε (kpPowerCenterDeterminantTwist D c Ψ ω) := by
  let _ := D.adelicTopology
  refine ⟨?_, ?_, ?_⟩
  · have h : Continuous fun m : M => Ψ.onIdeles (kpPowerCenterDeterminant D c m) :=
      (map_continuous Ψ.onIdeles).comp (continuous_kpPowerCenterDeterminant D c hOpen hπ)
    exact hω.1.mul h
  · intro a
    rw [kpPowerCenterDeterminantTwist_apply, hω.2.1 a, kpPowerCenterDeterminant_apply]
    change ε a * Ψ.onIdeles (Matrix.GeneralLinearGroup.det (p (inl D.cocycle a))) = ε a
    rw [kpNumberFieldAdelicProjection_inl, map_one, map_one, mul_one]
  · intro t m hm
    have ht : p m = diag (fun k => Langlands.Global.diagonalUnits K (t k)) := by
      rw [hm, hσ]
      apply Units.ext
      apply Matrix.ext
      intro k l
      rw [AdelicGL.rational_apply]
      simp only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
      by_cases h : k = l
      · subst l
        simp only [Matrix.diagonal_apply_eq]
        rfl
      · simp only [Matrix.diagonal_apply_ne _ h, map_zero]
    rw [kpPowerCenterDeterminantTwist_apply, hω.2.2 t m hm,
      kpPowerCenterDeterminant_of_projection_eq D c ht,
      ← map_prod, HeckeCharacter.onIdeles_diagonalUnits, mul_one]

end Topology

/-- A twist by a Hecke character `Ψ` of the determinant with `|Ψ| = |·|^a` adds `a` to every
coordinate of a real exponent. -/
theorem IsKPEisensteinExponent.determinantTwist {ω : M →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinExponent D c ω l) {Ψ : HeckeCharacter K} {a : ℝ}
    (hΨ : ∀ x : IdeleClasses K,
      ‖(Ψ x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ a) :
    IsKPEisensteinExponent D c (kpPowerCenterDeterminantTwist D c Ψ ω) (fun i => l i + a) := by
  intro m t ht
  have hpos (i : Fin r) : 0 < ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) :=
    IdeleAbsoluteValue.full_pos K (t i)
  rw [kpPowerCenterDeterminantTwist_apply, Units.val_mul, norm_mul, hω m t ht,
    kpPowerCenterDeterminant_of_projection_eq D c ht]
  change _ * ‖(Ψ (ideleClassMap K (∏ k, t k)) : ℂ)‖ = _
  rw [hΨ, IdeleAbsoluteValue.ideleClass_class, map_prod, Units.coe_prod, NNReal.coe_prod,
    ← Real.finsetProd_rpow _ _ fun i _ => (hpos i).le, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Real.rpow_add (hpos i) _ _).symm

/-- A twist by a Hecke character of the determinant preserves exceptionality: the
determinant is trivial on the elements over the power coroots. -/
theorem IsKPAdelicExceptionalCharacter.determinantTwist {ω : M →* ℂˣ}
    (hω : IsKPAdelicExceptionalCharacter D c ω) (Ψ : HeckeCharacter K) :
    IsKPAdelicExceptionalCharacter D c (kpPowerCenterDeterminantTwist D c Ψ ω) := by
  classical
  intro i j hj x m m' hpm hpm' hm
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  have h1 : Matrix.GeneralLinearGroup.det (p m) = 1 := by
    rw [hpm, det_diagonalMatrixUnits]
    simp only [Pi.mul_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_pi_mulSingle',
      Finset.prod_pi_mulSingle']
    simp
  have hdet : kpPowerCenterDeterminant D c ⟨_, hm⟩ = 1 := by
    rw [kpPowerCenterDeterminant_apply]
    simp only [map_mul, map_pow, map_inv, h1, one_pow, one_mul, inv_one, mul_one,
      mul_inv_cancel]
  rw [kpPowerCenterDeterminantTwist_apply, hdet, map_one, mul_one]
  exact hω i j hj x m m' hpm hpm' hm

end Langlands.KazhdanPatterson
