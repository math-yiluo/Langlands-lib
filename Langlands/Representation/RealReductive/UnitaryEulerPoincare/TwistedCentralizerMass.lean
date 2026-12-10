import Langlands.Representation.RealReductive.UnitaryEulerPoincare.CentralizerMass
import Langlands.Shimura.Unitary.UnitaryTwistedNorm
import Langlands.TraceFormula.TwistedOrbitalConjugation

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open MeasureTheory MeasureTheory.Measure Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace
  Langlands.TraceFormula Langlands.Shimura.KottwitzReal Langlands.BaseChange
open scoped Real

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

variable {n : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))

/-! ## Algebra of the twisted centralizer -/

/-- Two matrices commuting with a regular unit commute with each other. -/
theorem commute_of_commute_regular {a : ComplexGroup n} (ha : ClozelRealPlace.IsRegular a)
    {x y : MatrixAlgebra n} (hx : Commute x a.val) (hy : Commute y a.val) : Commute x y := by
  obtain ⟨_, _, _, hrange⟩ := regularMatrixCentralizerAlgebra ℂ n (matrixOf a) ha
  have hx' : Commute (x ()) (matrixOf a) := congrFun hx.eq ()
  have hy' : Commute (y ()) (matrixOf a) := congrFun hy.eq ()
  obtain ⟨p, hp⟩ := (hrange (x ())).2 hx'
  obtain ⟨q, hq⟩ := (hrange (y ())).2 hy'
  show x * y = y * x
  funext i
  cases i
  change x () * y () = y () * x ()
  rw [← hp, ← hq]
  exact ((Commute.all p q).map (charpolyRootEvaluation (matrixOf a))).eq

theorem commute_val {a b : ComplexGroup n} (h : Commute a b) :
    Commute (a : MatrixAlgebra n) (b : MatrixAlgebra n) :=
  show (a : MatrixAlgebra n) * b = b * a from congrArg Units.val h.eq

theorem inverseUnits_inverseUnits (x : ComplexGroup n) :
    σ.inverseUnits (σ.inverseUnits x) = x := by
  change σ.units ((σ.units x⁻¹)⁻¹) = x
  rw [← AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]

theorem inverseUnits_of_mem_unitary (t : σ.unitary) :
    σ.inverseUnits (t : ComplexGroup n) = t :=
  t.2.symm

theorem inverseUnits_eq_iff_mem_unitary (x : ComplexGroup n) :
    σ.inverseUnits x = x ↔ x ∈ σ.unitary :=
  ⟨fun h => h.symm, fun h => (inverseUnits_of_mem_unitary σ ⟨x, h⟩)⟩

variable {σ}

/-- A unit whose twisted norm is a unitary point `t` commutes with `t`. -/
theorem commute_of_twistedNorm {δ₀ : ComplexGroup n} {t : σ.unitary}
    (hN : σ.twistedNorm δ₀ = t) : Commute δ₀ (t : ComplexGroup n) := by
  have hθt := inverseUnits_of_mem_unitary σ t
  rw [← hN] at hθt
  have hθθ := inverseUnits_inverseUnits σ δ₀
  unfold AlgebraInvolution.twistedNorm at hθt hN
  rw [map_mul, hθθ] at hθt
  show δ₀ * t = t * δ₀
  rw [← hN]
  calc δ₀ * (δ₀ * σ.inverseUnits δ₀) = δ₀ * (σ.inverseUnits δ₀ * δ₀) := by rw [hθt]
    _ = δ₀ * σ.inverseUnits δ₀ * δ₀ := by group

/-- An element of the twisted centralizer of `δ₀` commutes with the twisted norm of `δ₀`. -/
theorem commute_twistedNorm_of_mem {δ₀ x : ComplexGroup n}
    (hx : x ∈ twistedCentralizer σ.inverseUnits δ₀) : Commute x (σ.twistedNorm δ₀) := by
  have h := AlgebraInvolution.twistedNorm_twistedConj σ x δ₀
  have hx' : twistedConj σ.inverseUnits x δ₀ = δ₀ := hx
  rw [hx'] at h
  show x * σ.twistedNorm δ₀ = σ.twistedNorm δ₀ * x
  calc x * σ.twistedNorm δ₀ = x * (x⁻¹ * σ.twistedNorm δ₀ * x) := by rw [← h]
    _ = σ.twistedNorm δ₀ * x := by group

/-- **The twisted centralizer at a point with regular unitary norm `t`** is the centralizer of
`t` in the unitary group. -/
theorem mem_twistedCentralizer_iff {δ₀ : ComplexGroup n} {t : σ.unitary}
    (ht : ClozelRealPlace.IsRegular (t : ComplexGroup n)) (hN : σ.twistedNorm δ₀ = t)
    (x : ComplexGroup n) :
    x ∈ twistedCentralizer σ.inverseUnits δ₀ ↔ x ∈ σ.unitary ∧ Commute x (t : ComplexGroup n) := by
  have hδt := commute_of_twistedNorm hN
  have hcomm : ∀ {x : ComplexGroup n}, Commute x (t : ComplexGroup n) → Commute x δ₀ :=
    fun {x} hxt => Units.ext (commute_of_commute_regular ht (commute_val hxt)
      (commute_val hδt)).eq
  constructor
  · intro hx
    have hxt : Commute x (t : ComplexGroup n) := hN ▸ commute_twistedNorm_of_mem hx
    have hxd := hcomm hxt
    refine ⟨(inverseUnits_eq_iff_mem_unitary σ x).1 ?_, hxt⟩
    have hx' : x⁻¹ * δ₀ * σ.inverseUnits x = δ₀ := hx
    calc σ.inverseUnits x = δ₀⁻¹ * (x * (x⁻¹ * δ₀ * σ.inverseUnits x)) := by group
      _ = δ₀⁻¹ * (x * δ₀) := by rw [hx']
      _ = δ₀⁻¹ * (δ₀ * x) := by rw [hxd.eq]
      _ = x := by group
  · rintro ⟨hxU, hxt⟩
    have hxd := hcomm hxt
    show x⁻¹ * δ₀ * σ.inverseUnits x = δ₀
    rw [(inverseUnits_eq_iff_mem_unitary σ x).2 hxU]
    calc x⁻¹ * δ₀ * x = x⁻¹ * (x * δ₀) := by rw [hxd.eq]; group
      _ = δ₀ := by group

theorem mem_unitaryCentralizer_iff (t x : σ.unitary) :
    x ∈ twistedCentralizer (MonoidHom.id σ.unitary) t ↔
      Commute (x : ComplexGroup n) (t : ComplexGroup n) := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply]
  constructor
  · intro h
    have h' : (x : ComplexGroup n)⁻¹ * t * x = t := congrArg Subtype.val h
    show (x : ComplexGroup n) * t = t * x
    calc (x : ComplexGroup n) * t = x * ((x : ComplexGroup n)⁻¹ * t * x) := by rw [h']
      _ = t * x := by group
  · intro h
    apply Subtype.ext
    change (x : ComplexGroup n)⁻¹ * t * x = t
    calc (x : ComplexGroup n)⁻¹ * t * x = (x : ComplexGroup n)⁻¹ * (x * t) := by
          rw [h.eq]; group
      _ = t := by group

/-- The identification of the twisted centralizer of `δ₀` with the centralizer of its norm `t`
in the unitary group: the identity on matrices. -/
def twistedCentralizerEquiv {δ₀ : ComplexGroup n} {t : σ.unitary}
    (ht : ClozelRealPlace.IsRegular (t : ComplexGroup n)) (hN : σ.twistedNorm δ₀ = t) :
    twistedCentralizer σ.inverseUnits δ₀ ≃ₜ* twistedCentralizer (MonoidHom.id σ.unitary) t where
  toFun x := ⟨⟨x.1, ((mem_twistedCentralizer_iff ht hN x.1).1 x.2).1⟩,
    (mem_unitaryCentralizer_iff t _).2 ((mem_twistedCentralizer_iff ht hN x.1).1 x.2).2⟩
  invFun y := ⟨y.1.1, (mem_twistedCentralizer_iff ht hN y.1.1).2
    ⟨y.1.2, (mem_unitaryCentralizer_iff t y.1).1 y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The twisted centralizer Lie algebra at a point with regular unitary norm `t` is the
centralizer Lie algebra of `t` in the unitary group. -/
theorem twistedCentralizerLie_eq {δ₀ : ComplexGroup n} {t : σ.unitary}
    (ht : ClozelRealPlace.IsRegular (t : ComplexGroup n)) (hN : σ.twistedNorm δ₀ = t) :
    twistedCentralizerLie σ δ₀ =
      unitaryCentralizerLie σ ((t : ComplexGroup n) : MatrixAlgebra n) := by
  set d : MatrixAlgebra n := δ₀.val
  set d' : MatrixAlgebra n := (δ₀⁻¹ : ComplexGroup n).val
  set T : MatrixAlgebra n := (t : ComplexGroup n).val
  have hdd' : d * d' = 1 := δ₀.mul_inv
  have hd'd : d' * d = 1 := δ₀.inv_mul
  have hT : T = d * σ d' := congrArg Units.val hN.symm
  have hσdd' : σ d' * σ d = 1 := by rw [← σ.apply_mul, hdd', σ.apply_one]
  have hdT : Commute d T := commute_val (commute_of_twistedNorm hN)
  have hcomm : ∀ {X : MatrixAlgebra n}, Commute X T → Commute X d := fun hX =>
    commute_of_commute_regular ht hX hdT
  ext X
  rw [twistedCentralizerLie, unitaryCentralizerLie, LinearMap.mem_ker, Submodule.mem_inf,
    LinearMap.mem_ker, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
  simp only [LinearMap.add_apply, LinearMap.id_apply, AlgebraInvolution.twistLinear_apply,
    mem_singleton_iff, forall_eq]
  change X + d * σ X * d' = 0 ↔ X + σ X = 0 ∧ T * X = X * T
  have hσd'd : σ d * σ d' = 1 := by rw [← σ.apply_mul, hd'd, σ.apply_one]
  have hTS : T * (σ d * d') = 1 := by
    rw [hT]
    calc d * σ d' * (σ d * d') = d * (σ d' * σ d) * d' := by noncomm_ring
      _ = 1 := by rw [hσdd', mul_one, hdd']
  constructor
  · intro h
    have h' : d * σ X * d' = -X := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h
    have hσX : σ X = -(d' * X * d) := by
      calc σ X = (d' * d) * σ X * (d' * d) := by rw [hd'd, one_mul, mul_one]
        _ = d' * (d * σ X * d') * d := by noncomm_ring
        _ = -(d' * X * d) := by rw [h']; noncomm_ring
    have hX : X = (σ d * d') * X * T := by
      calc X = σ (σ X) := (σ.apply_apply X).symm
        _ = σ (-(d' * X * d)) := by rw [hσX]
        _ = -(σ d * (σ X * σ d')) := by rw [map_neg, σ.apply_mul, σ.apply_mul]
        _ = (σ d * d') * X * T := by rw [hσX, hT]; noncomm_ring
    have hXT : T * X = X * T := by
      calc T * X = T * ((σ d * d') * X * T) := congrArg (T * ·) hX
        _ = (T * (σ d * d')) * X * T := by noncomm_ring
        _ = X * T := by rw [hTS, one_mul]
    have hXd : Commute X d := hcomm hXT.symm
    have hσX' : σ X = -X := by
      calc σ X = -(d' * X * d) := hσX
        _ = -(d' * (d * X)) := by rw [mul_assoc, hXd.eq]
        _ = -X := by rw [← mul_assoc, hd'd, one_mul]
    exact ⟨by rw [hσX', add_neg_cancel], hXT⟩
  · rintro ⟨h1, h2⟩
    have hXd : Commute X d := hcomm h2.symm
    have hσX : σ X = -X := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h1
    calc X + d * σ X * d' = X - d * X * d' := by rw [hσX]; noncomm_ring
      _ = X - X * (d * d') := by rw [← hXd.eq]; noncomm_ring
      _ = 0 := by rw [hdd', mul_one, sub_self]

/-! ## Transport along twisted conjugation -/

variable (σ)

/-- Twisted conjugation by `y` carries the twisted centralizer Lie algebra of `δ` to that of
`y⁻¹ δ θ(y)`, by `X ↦ y⁻¹ X y`. -/
theorem twistLinear_unitsConj (δ y : ComplexGroup n) (X : MatrixAlgebra n) :
    σ.twistLinear (twistedConj σ.inverseUnits y δ) (unitsConjAlgEquiv y X) =
      unitsConjAlgEquiv y (σ.twistLinear δ X) := by
  set a : MatrixAlgebra n := y.val
  set b : MatrixAlgebra n := (y⁻¹ : ComplexGroup n).val
  have hab : a * b = 1 := y.mul_inv
  have hσba : σ b * σ a = 1 := by rw [← σ.apply_mul, hab, σ.apply_one]
  have h1 : ((twistedConj σ.inverseUnits y δ : ComplexGroup n) : MatrixAlgebra n) =
      b * δ.val * σ b := rfl
  have h2 : (((twistedConj σ.inverseUnits y δ)⁻¹ : ComplexGroup n) : MatrixAlgebra n) =
      σ a * (δ⁻¹ : ComplexGroup n).val * a := by
    rw [twistedConj_apply, mul_inv_rev, mul_inv_rev, inv_inv]
    change ((σ.units y⁻¹)⁻¹ * (δ⁻¹ * y) : ComplexGroup n).val = _
    rw [← AlgebraInvolution.units_inv, inv_inv, Units.val_mul, Units.val_mul,
      AlgebraInvolution.units_val, mul_assoc]
  rw [AlgebraInvolution.twistLinear_apply, AlgebraInvolution.twistLinear_apply, h1, h2,
    unitsConjAlgEquiv_apply, unitsConjAlgEquiv_apply, σ.apply_mul, σ.apply_mul]
  calc b * δ.val * σ b * (σ a * (σ X * σ b)) * (σ a * (δ⁻¹ : ComplexGroup n).val * a) =
      b * δ.val * (σ b * σ a) * σ X * (σ b * σ a) * (δ⁻¹ : ComplexGroup n).val * a := by
        noncomm_ring
    _ = b * (δ.val * σ X * (δ⁻¹ : ComplexGroup n).val) * a := by
        rw [hσba, mul_one, mul_one]; noncomm_ring

theorem map_twistedCentralizerLie (δ y : ComplexGroup n) :
    (twistedCentralizerLie σ δ).map (unitsConjAlgEquiv y).toLinearMap =
      twistedCentralizerLie σ (twistedConj σ.inverseUnits y δ) := by
  have hkey : ∀ X, (LinearMap.id + σ.twistLinear (twistedConj σ.inverseUnits y δ) :
      MatrixAlgebra n →ₗ[ℝ] MatrixAlgebra n) (unitsConjAlgEquiv y X) =
      unitsConjAlgEquiv y ((LinearMap.id + σ.twistLinear δ :
        MatrixAlgebra n →ₗ[ℝ] MatrixAlgebra n) X) := by
    intro X
    simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, twistLinear_unitsConj]
  ext Z
  simp only [twistedCentralizerLie, Submodule.mem_map, LinearMap.mem_ker,
    AlgEquiv.toLinearMap_apply]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [hkey, hX, map_zero]
  · intro hZ
    refine ⟨(unitsConjAlgEquiv y).symm Z, ?_, AlgEquiv.apply_symm_apply _ _⟩
    apply (unitsConjAlgEquiv y).injective
    rw [← hkey, AlgEquiv.apply_symm_apply, hZ, map_zero]

/-- Transport of a Haar measure with trace density along twisted conjugation of twisted
centralizers; the total mass is unchanged. -/
theorem twistedCentralizer_conj (δ y : ComplexGroup n)
    (μ : Measure (twistedCentralizer σ.inverseUnits δ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ (fun h => ((h : ComplexGroup n) : MatrixAlgebra n))
      (twistedCentralizerLie σ δ) c) :
    IsHaarMeasure (μ.map (twistedCentralizerConj σ.inverseUnits y δ)) ∧
      ClozelRealPlace.HasTraceDensity (μ.map (twistedCentralizerConj σ.inverseUnits y δ))
        (fun h => ((h : ComplexGroup n) : MatrixAlgebra n))
        (twistedCentralizerLie σ (twistedConj σ.inverseUnits y δ)) c ∧
      μ.map (twistedCentralizerConj σ.inverseUnits y δ) univ = μ univ := by
  let e := twistedCentralizerConj σ.inverseUnits y δ
  refine ⟨e.isHaarMeasure_map μ,
    hasTraceDensity_map_unitsConj hμ e.toHomeomorph y (map_twistedCentralizerLie σ δ y)
      fun h => rfl, ?_⟩
  change (μ.map e.toHomeomorph.toMeasurableEquiv) univ = μ univ
  rw [MeasurableEquiv.map_apply, preimage_univ]

/-- **Mass of the twisted centralizer at a point with regular elliptic norm**: for a Haar measure
of trace density `c`, `c > 0` and the total mass is `c (2π)^n`. -/
theorem twisted_centralizer_mass {p : ℕ}
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    (δ : ComplexGroup n) (hr : ClozelRealPlace.IsRegular (σ.twistedNorm δ))
    (he : ClozelRealPlace.IsElliptic (σ.twistedNorm δ))
    (μ : Measure (twistedCentralizer σ.inverseUnits δ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ (fun h => ((h : ComplexGroup n) : MatrixAlgebra n))
      (twistedCentralizerLie σ δ) c) :
    (μ univ).toReal = c * (2 * π) ^ n ∧ 0 < c := by
  obtain ⟨t, ht⟩ := exists_isConj_unitary σ hσ hr he
  have hreg := (isRegular_iff_and_isElliptic_iff_of_isConj ht).1.1 hr
  have hell := (isRegular_iff_and_isElliptic_iff_of_isConj ht).2.1 he
  obtain ⟨y, hy⟩ := isConj_iff.mp ht
  have hN : σ.twistedNorm (twistedConj σ.inverseUnits y⁻¹ δ) = t := by
    rw [AlgebraInvolution.twistedNorm_twistedConj, inv_inv, hy]
  obtain ⟨h1, h2, h3⟩ := twistedCentralizer_conj σ δ y⁻¹ μ hμ
  let ψ := twistedCentralizerEquiv hreg hN
  let μ' := (μ.map (twistedCentralizerConj σ.inverseUnits y⁻¹ δ)).map ψ
  have h4 : IsHaarMeasure μ' := ψ.isHaarMeasure_map _
  have hid : (unitsConjAlgEquiv (1 : ComplexGroup n)).toLinearMap = LinearMap.id :=
    LinearMap.ext fun X => by simp
  have h5 : ClozelRealPlace.HasTraceDensity μ'
      (fun h => (((h : σ.unitary) : ComplexGroup n) : MatrixAlgebra n))
      (unitaryCentralizerLie σ ((t : ComplexGroup n) : MatrixAlgebra n)) c :=
    hasTraceDensity_map_unitsConj h2 ψ.toHomeomorph 1
      (by rw [hid, Submodule.map_id, twistedCentralizerLie_eq hreg hN])
      fun h => by rw [unitsConjAlgEquiv_apply, inv_one, Units.val_one, one_mul, mul_one]; rfl
  have h6 : μ' univ = μ univ := by
    change ((μ.map (twistedCentralizerConj σ.inverseUnits y⁻¹ δ)).map
      ψ.toHomeomorph.toMeasurableEquiv) univ = μ univ
    rw [MeasurableEquiv.map_apply, preimage_univ, h3]
  obtain ⟨hm, hc⟩ := unitary_centralizer_mass σ hσ t hreg hell μ' h5
  rw [h6] at hm
  exact ⟨hm, hc⟩

end Langlands.RealReductive.UnitaryEulerPoincare
