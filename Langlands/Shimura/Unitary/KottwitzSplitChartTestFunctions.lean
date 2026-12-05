import Langlands.Shimura.Unitary.KottwitzSplitChartMeasureNormalization

/-!
# The test function `φ_j` of a split chart in factor coordinates

At an unramified chart above a prime `p` at which every place of `E` splits in `K`, the group of
a test datum is `Π_{w upper} GL_{r+1}(K_w ⊗[ℚ_p] L) × GL_1(L)` (`extensionCoordinates`), and each
factor `GL_{r+1}(K_w ⊗[ℚ_p] L)` is a product of copies of `GL_{r+1}(L'_w)` over a factor field
`L'_w` through twisted coordinates `κ_w` (`SplitFactorData`). This module shows that the test
function `φ_j = 1_{J t J}` (`TestDatum.phi`) is the product of the indicators of the double cosets
of the coordinates of the Hodge representative `t` in the spherical Hecke algebras of the factor
fields and of `GL_1(L)`.

## Main results

* `complexHeckeFunction_phi_apply`: `φ_j` is the indicator of the double coset `J t J`.
* `factorCoordinates`, `factorTestFunction`, `multiplierTestFunction`: the coordinates and the
  factor test functions.
* `complexHeckeFunction_phi_eq_prod`: the product formula.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence

section Phi

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

open scoped Classical in
/-- The test function `φ_j` is the indicator of the double coset `J t J` of the Hodge
representative `t` for the extension level `J`. -/
theorem complexHeckeFunction_phi_apply (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (δ : D.ExtensionPoints) :
    complexHeckeFunction D.phi δ =
      if ∃ a ∈ D.extensionSubgroup, ∃ b ∈ D.extensionSubgroup, δ = a * D.representative * b
      then 1 else 0 := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  unfold complexHeckeFunction TestDatum.phi LevelHecke.doubleCoset
  have h := LevelHecke.heckeElement_apply ℚ D.extensionLevel D.extensionLevel D.representative
    (δ : D.ExtensionPoints ⧸ D.extensionLevel.subgroup)
  erw [h]
  have key : ((δ : D.ExtensionPoints ⧸ D.extensionSubgroup) ∈ MulAction.orbit
      D.extensionLevel.subgroup ((D.representative : D.ExtensionPoints) :
        D.ExtensionPoints ⧸ D.extensionLevel.subgroup)) ↔
      ∃ a ∈ D.extensionSubgroup, ∃ b ∈ D.extensionSubgroup, δ = a * D.representative * b := by
    constructor
    · rintro ⟨⟨a, ha⟩, hab⟩
      have h : (a * D.representative)⁻¹ * δ ∈ D.extensionSubgroup := QuotientGroup.eq.mp hab
      refine ⟨a, ha, (a * D.representative)⁻¹ * δ, h, ?_⟩
      group
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      apply QuotientGroup.eq.mpr
      change (a * D.representative)⁻¹ * (a * D.representative * b) ∈ D.extensionSubgroup
      rw [show (a * D.representative)⁻¹ * (a * D.representative * b) = b by group]
      exact hb
  by_cases h : ∃ a ∈ D.extensionSubgroup, ∃ b ∈ D.extensionSubgroup,
      δ = a * D.representative * b
  · have hP := key.mpr h
    rw [ite_eq_left h]
    split_ifs with hc
    · simp
    · exact absurd hP hc
  · have hP : ¬ ((δ : D.ExtensionPoints ⧸ D.extensionSubgroup) ∈ MulAction.orbit
        D.extensionLevel.subgroup ((D.representative : D.ExtensionPoints) :
          D.ExtensionPoints ⧸ D.extensionLevel.subgroup)) := fun h' => h (key.mp h')
    rw [ite_eq_right h]
    split_ifs with hc
    · exact absurd hc hP
    · simp

end Phi

section FactorPhi

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- The twisted factor coordinates of the component at the upper place `w`. -/
def factorCoordinates (w : UpperPlace E K p) (δ : D.ExtensionPoints) :
    Fin ((F w).m + 1) → GeneralLinear (r + 1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier :=
  cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc' (upperFactor D hsplit w δ)

/-- The factor coordinates are multiplicative. -/
theorem factorCoordinates_mul (w : UpperPlace E K p) (δ δ' : D.ExtensionPoints) :
    factorCoordinates D hsplit F w (δ * δ') =
      factorCoordinates D hsplit F w δ * factorCoordinates D hsplit F w δ' := by
  unfold factorCoordinates
  rw [map_mul, map_mul]

/-- The indicator of the double coset of the `s`-th twisted coordinate of the Hodge
representative at `w`, in the spherical Hecke algebra of the factor field. -/
def factorTestFunction (w : UpperPlace E K p) (s : Fin ((F w).m + 1)) :
    SphericalHeckeAlgebra
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r :=
  Hecke.HeckeAlgebra.Corner.doubleCoset (sphericalOpenSubgroup _ r)
    (sphericalOpenSubgroup_isCompact _ r) (sphericalHaar _ r)
    (factorCoordinates D hsplit F w D.representative s)

/-- The indicator of the double coset of the multiplier of the Hodge representative, in the
spherical Hecke algebra of `GL_1(L)`. -/
def multiplierTestFunction : SphericalHeckeAlgebra D.extension.field 0 :=
  Hecke.HeckeAlgebra.Corner.doubleCoset (sphericalOpenSubgroup _ 0)
    (sphericalOpenSubgroup_isCompact _ 0) (sphericalHaar _ 0)
    (D.multiplierFactor D.representative)

open scoped Classical in
/-- The value of a factor test function: the indicator of the double coset. -/
theorem factorTestFunction_apply (w : UpperPlace E K p) (s : Fin ((F w).m + 1))
    (g : GeneralLinear (r + 1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) :
    factorTestFunction D hsplit F w s g =
      if ∃ a ∈ sphericalSubgroup _ r, ∃ b ∈ sphericalSubgroup _ r,
        g = a * factorCoordinates D hsplit F w D.representative s * b then 1 else 0 := by
  unfold factorTestFunction
  rw [Hecke.HeckeAlgebra.Corner.doubleCoset_apply_of_mass_one _ _ _ (sphericalHaar_real_self _ r)]
  simp only [Set.indicator_apply, Hecke.TestFunction.mem_doubleCosetSet]
  rfl

open scoped Classical in
/-- The value of the multiplier test function: the indicator of the double coset. -/
theorem multiplierTestFunction_apply (g : GeneralLinear 1 D.extension.field.Carrier) :
    multiplierTestFunction D g =
      if ∃ a ∈ sphericalSubgroup D.extension.field 0, ∃ b ∈ sphericalSubgroup D.extension.field 0,
        g = a * D.multiplierFactor D.representative * b then 1 else 0 := by
  unfold multiplierTestFunction
  rw [Hecke.HeckeAlgebra.Corner.doubleCoset_apply_of_mass_one _ _ _ (sphericalHaar_real_self _ 0)]
  simp only [Set.indicator_apply, Hecke.TestFunction.mem_doubleCosetSet]
  rfl

/-- The multiplier coordinate is multiplicative. -/
theorem multiplierFactor_mul (δ δ' : D.ExtensionPoints) :
    D.multiplierFactor (δ * δ') = D.multiplierFactor δ * D.multiplierFactor δ' :=
  map_mul _ _ _

/-- The double coset condition of `φ_j` splits into the conditions on the twisted factor
coordinates and on the multiplier. -/
theorem doubleCoset_iff_factorCoordinates (δ : D.ExtensionPoints) :
    (∃ a ∈ D.extensionSubgroup, ∃ b ∈ D.extensionSubgroup, δ = a * D.representative * b) ↔
      (∀ (w : UpperPlace E K p) (s : Fin ((F w).m + 1)),
        ∃ a ∈ sphericalSubgroup
          (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r,
        ∃ b ∈ sphericalSubgroup
          (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r,
          factorCoordinates D hsplit F w δ s =
            a * factorCoordinates D hsplit F w D.representative s * b) ∧
      ∃ a ∈ sphericalSubgroup D.extension.field 0, ∃ b ∈ sphericalSubgroup D.extension.field 0,
        D.multiplierFactor δ = a * D.multiplierFactor D.representative * b := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_extensionSubgroup_iff_factorCoordinates D hsplit F] at ha hb
    refine ⟨fun w s => ⟨factorCoordinates D hsplit F w a s, ha.1 w s,
      factorCoordinates D hsplit F w b s, hb.1 w s, ?_⟩,
      ⟨D.multiplierFactor a, ha.2, D.multiplierFactor b, hb.2, ?_⟩⟩
    · rw [factorCoordinates_mul, factorCoordinates_mul]
      rfl
    · rw [multiplierFactor_mul, multiplierFactor_mul]
  · rintro ⟨hf, a₁, ha₁, b₁, hb₁, h₁⟩
    choose a ha b hb hab using hf
    let κ := fun w : UpperPlace E K p =>
      cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc'
    let ε := extensionCoordinatesMulEquiv D hsplit
    let A : D.ExtensionPoints := ε.symm (fun w => (κ w).symm (a w), a₁)
    let B : D.ExtensionPoints := ε.symm (fun w => (κ w).symm (b w), b₁)
    have hεA : ε A = (fun w => (κ w).symm (a w), a₁) := ε.apply_symm_apply _
    have hεB : ε B = (fun w => (κ w).symm (b w), b₁) := ε.apply_symm_apply _
    have hupA : ∀ w, upperFactor D hsplit w A = (κ w).symm (a w) := by
      intro w
      rw [← extensionCoordinatesMulEquiv_fst D hsplit]
      exact congrArg (fun y => y.1 w) hεA
    have hupB : ∀ w, upperFactor D hsplit w B = (κ w).symm (b w) := by
      intro w
      rw [← extensionCoordinatesMulEquiv_fst D hsplit]
      exact congrArg (fun y => y.1 w) hεB
    have hmA : D.multiplierFactor A = a₁ := by
      rw [← extensionCoordinatesMulEquiv_snd D hsplit]
      exact congrArg Prod.snd hεA
    have hmB : D.multiplierFactor B = b₁ := by
      rw [← extensionCoordinatesMulEquiv_snd D hsplit]
      exact congrArg Prod.snd hεB
    have hcA : ∀ w, factorCoordinates D hsplit F w A = a w := by
      intro w
      change κ w (upperFactor D hsplit w A) = a w
      rw [hupA]
      exact (κ w).apply_symm_apply _
    have hcB : ∀ w, factorCoordinates D hsplit F w B = b w := by
      intro w
      change κ w (upperFactor D hsplit w B) = b w
      rw [hupB]
      exact (κ w).apply_symm_apply _
    refine ⟨A, ?_, B, ?_, ?_⟩
    · rw [mem_extensionSubgroup_iff_factorCoordinates D hsplit F]
      refine ⟨fun w s => ?_, hmA ▸ ha₁⟩
      change factorCoordinates D hsplit F w A s ∈ _
      rw [hcA]
      exact ha w s
    · rw [mem_extensionSubgroup_iff_factorCoordinates D hsplit F]
      refine ⟨fun w s => ?_, hmB ▸ hb₁⟩
      change factorCoordinates D hsplit F w B s ∈ _
      rw [hcB]
      exact hb w s
    · apply ε.injective
      refine Prod.ext (funext fun w => ?_) ?_
      · change upperFactor D hsplit w δ = upperFactor D hsplit w (A * D.representative * B)
        apply (κ w).injective
        change factorCoordinates D hsplit F w δ =
          factorCoordinates D hsplit F w (A * D.representative * B)
        rw [factorCoordinates_mul, factorCoordinates_mul, hcA, hcB]
        funext s
        exact hab w s
      · change D.multiplierFactor δ = D.multiplierFactor (A * D.representative * B)
        rw [multiplierFactor_mul, multiplierFactor_mul, hmA, hmB]
        exact h₁

open scoped Classical in
/-- At a split prime, `φ_j` is the product over the upper places `w` and the twisted coordinates
`s` of the factor test functions, times the multiplier test function. -/
theorem complexHeckeFunction_phi_eq_prod (δ : D.ExtensionPoints) :
    complexHeckeFunction D.phi δ =
      (∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
        factorTestFunction D hsplit F w s (factorCoordinates D hsplit F w δ s)) *
        multiplierTestFunction D (D.multiplierFactor δ) := by
  rw [complexHeckeFunction_phi_apply]
  simp only [factorTestFunction_apply, multiplierTestFunction_apply]
  have key := doubleCoset_iff_factorCoordinates D hsplit F δ
  by_cases h : ∃ a ∈ D.extensionSubgroup, ∃ b ∈ D.extensionSubgroup, δ = a * D.representative * b
  · obtain ⟨hf, hm⟩ := key.mp h
    rw [ite_eq_left h, ite_eq_left hm, mul_one]
    symm
    refine Finset.prod_eq_one fun w _ => Finset.prod_eq_one fun s _ => ?_
    exact ite_eq_left (hf w s)
  · rw [ite_eq_right h]
    by_cases hm : ∃ a ∈ sphericalSubgroup D.extension.field 0,
        ∃ b ∈ sphericalSubgroup D.extension.field 0,
          D.multiplierFactor δ = a * D.multiplierFactor D.representative * b
    · have hf : ¬ ∀ (w : UpperPlace E K p) (s : Fin ((F w).m + 1)),
          ∃ a ∈ sphericalSubgroup
            (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r,
          ∃ b ∈ sphericalSubgroup
            (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r,
            factorCoordinates D hsplit F w δ s =
              a * factorCoordinates D hsplit F w D.representative s * b :=
        fun hf => h (key.mpr ⟨hf, hm⟩)
      obtain ⟨w, hw⟩ := not_forall.mp hf
      obtain ⟨s, hws'⟩ := not_forall.mp hw
      rw [Finset.prod_eq_zero (Finset.mem_univ w)
        (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hws')), zero_mul]
    · rw [ite_eq_right hm, mul_zero]

end FactorPhi

end Langlands.Shimura.KottwitzLocal
