import Langlands.Covering.KazhdanPatterson.KPRankOneComparison
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit
import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergence.UnipotentSandwich

/-! # The residue expansion of the pole-cleared simple intertwiner at a trivial root character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter
open scoped _root_.Topology
open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent InversionRoot
  IsInversionRoot permutationInversions)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open Plancherel (finiteLaurentEvaluation)
open Conductor.UnramifiedPrincipalSeries (character ord valuation_eq_pow_ord)

attribute [local instance] trivialCoefficientAction

universe u

section Exponent

variable {F : Type u} [Field F] [ValuativeRel F] {ϖ : Fˣ}
  (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

/-- Left multiplication by a diagonal matrix adds the orders of its entries to the
    Iwasawa exponent. -/
theorem exponent_diagonalUnits_mul_eq {s : ℕ} (t : Fin (s + 1) → Fˣ)
    (x : GeneralLinear (s + 1) F) :
    exponent hϖ (diagonalUnits t * x) = fun i => ord hϖ (t i) + exponent hϖ x i := by
  let lam : Fin (s + 1) → ℤ := fun i => ord hϖ (t i)
  set e : Fin (s + 1) → Fˣ := fun i => (ϖ ^ lam i)⁻¹ * t i
  have he (i : Fin (s + 1)) : (ValuativeRel.valuation F) (e i : F) = 1 := by
    simp only [e, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      Units.val_zpow_eq_zpow_val, map_zpow₀, valuation_eq_pow_ord hϖ (t i)]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (GeneralLinear.Iwasawa.valuation_pos _ ϖ).ne')
  obtain ⟨u, hu, k, hk, hx⟩ := GeneralLinear.Iwasawa.exists_eq_exponent hϖ x
  have ht : diagonalUnits t * torus ϖ (exponent hϖ x) =
      torus ϖ (lam + exponent hϖ x) * diagonalUnits e := by
    rw [torus, torus, ← map_mul, ← map_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, Pi.add_apply, e, zpow_add]
    group
    exact mul_comm _ _
  refine GeneralLinear.Iwasawa.exponent_eq hϖ (Langlands.RankinSelberg.TwoBlockConvergence.diagonalUnits_conj_mem_upperUnipotent t hu)
    (mul_mem (GeneralLinear.Iwasawa.diagonalUnits_mem _ e he) hk) ?_
  calc
    diagonalUnits t * x = (diagonalUnits t * u * (diagonalUnits t)⁻¹) *
        ((diagonalUnits t * torus ϖ (exponent hϖ x)) * k) := by nth_rw 1 [hx]; group
    _ = _ := by
      simp only [ht, mul_assoc]
      rfl

/-- The Iwasawa multiplier at a parameter that is `1` away from one position. -/
theorem kpUnramifiedIwasawaMultiplier_update_one {s : ℕ} (a : Fin (s + 1)) (v : ℂˣ)
    (x : GeneralLinear (s + 1) F) :
    kpUnramifiedIwasawaMultiplier hϖ (Function.update 1 a v) x = v ^ exponent hϖ x a := by
  classical
  rw [kpUnramifiedIwasawaMultiplier, Finset.prod_eq_single a]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj, Pi.one_apply, one_zpow]
  · intro h
    exact absurd (Finset.mem_univ a) h

end Exponent

section Laurent

/-- A real parameter, clamped below at `1/2`, as a complex unit. -/
def rayUnit (r : ℝ) : ℂˣ :=
  Units.mk0 ((max r (1 / 2) : ℝ) : ℂ) (by
    have : (0 : ℝ) < max r (1 / 2) := lt_max_of_lt_right (by norm_num)
    exact_mod_cast this.ne')

theorem rayUnit_val (r : ℝ) : ((rayUnit r : ℂˣ) : ℂ) = ((max r (1 / 2) : ℝ) : ℂ) := rfl

theorem rayUnit_val_of_le {r : ℝ} (hr : 1 / 2 ≤ r) : ((rayUnit r : ℂˣ) : ℂ) = (r : ℂ) := by
  rw [rayUnit_val, max_eq_left hr]

theorem rayUnit_one : rayUnit 1 = 1 :=
  Units.ext (by rw [rayUnit_val_of_le (by norm_num)]; simp)

theorem continuous_rayUnit : Continuous rayUnit := by
  have hc : Continuous fun r : ℝ => ((max r (1 / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
  rw [Units.continuous_iff]
  refine ⟨hc, ?_⟩
  have h : (fun r : ℝ => (((rayUnit r)⁻¹ : ℂˣ) : ℂ)) = fun r => (((max r (1 / 2) : ℝ) : ℂ))⁻¹ := by
    funext r
    rw [Units.val_inv_eq_inv_val, rayUnit_val]
  rw [h]
  exact hc.inv₀ fun r => (rayUnit r).ne_zero

/-- Evaluation of a finite Laurent combination is continuous on the parameter torus. -/
theorem continuous_finiteLaurentEvaluation {m : ℕ} (p : AddMonoidAlgebra ℂ (Fin m → ℤ)) :
    Continuous fun c : Fin m → ℂˣ => finiteLaurentEvaluation c p := by
  induction p using AddMonoidAlgebra.induction_on with
  | of k =>
      have he : ∀ c : Fin m → ℂˣ,
          finiteLaurentEvaluation c (AddMonoidAlgebra.of ℂ (Fin m → ℤ) (Multiplicative.ofAdd k)) =
            ∏ i, ((c i ^ k i : ℂˣ) : ℂ) := by
        intro c
        rw [AddMonoidAlgebra.of_apply, Plancherel.finiteLaurentEvaluation_single, one_mul]
        rfl
      simp only [he]
      exact continuous_finsetProd _ fun i _ =>
        Units.continuous_val.comp ((continuous_apply i).zpow (k i))
  | add x y hx hy =>
      simp only [map_add]
      exact hx.add hy
  | smul r x hx =>
      simp only [map_smul, smul_eq_mul]
      exact continuous_const.mul hx

/-- Along the ray `r ↦ (1, …, r, …, 1)` the Laurent evaluation tends to its value at `1`
    as `r → 1⁻`. -/
theorem tendsto_finiteLaurentEvaluation_ray {m : ℕ} (a : Fin m)
    (p : AddMonoidAlgebra ℂ (Fin m → ℤ)) :
    Tendsto (fun r : ℝ => finiteLaurentEvaluation (Function.update 1 a (rayUnit r)) p)
      (𝓝[<] 1) (𝓝 (finiteLaurentEvaluation 1 p)) := by
  classical
  have hc : Continuous fun r : ℝ => Function.update (1 : Fin m → ℂˣ) a (rayUnit r) :=
    continuous_const.update a continuous_rayUnit
  have h1 : Function.update (1 : Fin m → ℂˣ) a (rayUnit 1) = 1 := by
    rw [rayUnit_one]
    funext j
    by_cases hj : j = a
    · subst hj
      rw [Function.update_self, Pi.one_apply]
    · rw [Function.update_of_ne hj]
  have := ((continuous_finiteLaurentEvaluation p).comp hc).tendsto 1
  rw [Function.comp_apply, h1] at this
  exact this.mono_left nhdsWithin_le_nhds

end Laurent

section Inversions

theorem permutationInversions_simpleSwap {s : ℕ} (i : Fin s) :
    permutationInversions (s + 1) (simpleSwap i) = {(i.castSucc, i.succ)} := by
  ext ⟨p, q⟩
  rw [GeneralLinear.mem_permutationInversions_iff, Finset.mem_singleton, Prod.mk.injEq,
    ← isInversionRoot_simpleSwap_iff i p q, IsInversionRoot, simpleSwap, Equiv.swap_inv]

end Inversions

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Transporting an intertwiner along an equality of inducing data does not change its
    scalar values on inputs with the same scalar values. -/
theorem scalarValue_ndrec_weylTwist {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F w) {P P' : KPPrincipalSeriesCharacter σ D ε}
    (h : P' = P) (I : KPPrincipalSeriesIntertwiner hn P' (P'.weylTwist hg))
    (f' : letI := D.topology; (P'.principalSeries hn).obj)
    (f : letI := D.topology; (P.principalSeries hn).obj)
    (hf : ∀ y, P'.scalarValue hn f' y = P.scalarValue hn f y) (x : σ.Extension) :
    (P.weylTwist hg).scalarValue hn
        ((Eq.ndrec (motive := fun Q => KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg)) I h) f)
          x =
      (P'.weylTwist hg).scalarValue hn (I f') x := by
  subst h
  have hff : f' = f := P'.scalarValue_injective hn (funext hf)
  subst hff
  rfl

variable {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

/-- The specialization at the identity parameters of a family of intertwiners, on scalar
    values. -/
theorem scalarValue_kpUnramifiedIntertwinerAtOne (P : KPPrincipalSeriesCharacter σ D ε)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F w) (R : KPUnramifiedIntertwinerFamily hϖ hn P hg)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    (P.weylTwist hg).scalarValue hn (kpUnramifiedIntertwinerAtOne hϖ hn P hg R f) x =
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P 1).weylTwist
        hg).scalarValue hn (R 1 (P.unramifiedSectionEquiv hϖ hn 1 f)) x := by
  refine scalarValue_ndrec_weylTwist hn hg (P.unramifiedTwist_one hϖ) (R 1) _ f (fun y => ?_) x
  refine (P.unramifiedSectionEquiv_scalarValue hϖ hn 1 f y).trans ?_
  simp [kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier]

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- On the ray through a trivial simple root character, the twisted root character of the
    simple root is the unramified character with uniformizer value `vⁿ`. -/
theorem kpUnramifiedRootCharacters_update_one (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1) (v : ℂˣ) :
    kpUnramifiedRootCharacters hϖ P H c hA hσ (Function.update 1 i.castSucc v) i.castSucc i.succ =
      character hϖ (v ^ n) := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  unfold kpUnramifiedRootCharacters
  rw [kpRootPowerCharacter_unramifiedTwist, hχ, Function.update_self,
    Function.update_of_ne hab.symm, Pi.one_apply, one_pow, div_one]
  exact one_mul (character hϖ (v ^ n))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpInverseTateFactor_character (v : ℂˣ) :
    kpInverseTateFactor ϖ (character hϖ v) = 1 - (v : ℂ) := by
  classical
  have hu : ∀ a ∈ FML.unitGroup F, character hϖ v a = 1 := fun a ha =>
    Conductor.UnramifiedPrincipalSeries.character_unit hϖ v ((Valuation.mem_unitGroup_iff _ _ a).mp ha)
  unfold kpInverseTateFactor
  rw [ite_eq_left hu, Conductor.UnramifiedPrincipalSeries.character_uniformizer]

/-- On the ray, the regularizing factor of the simple intertwiner is `1 - rⁿ`. -/
theorem kpIntertwiningRegularizingFactor_ray (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1)
    {r : ℝ} (hr : 1 / 2 ≤ r) :
    kpIntertwiningRegularizingFactor ϖ (simpleSwap i)
        (kpUnramifiedRootCharacters hϖ P H c hA hσ (Function.update 1 i.castSucc (rayUnit r))) =
      1 - (r : ℂ) ^ n := by
  rw [kpIntertwiningRegularizingFactor, permutationInversions_simpleSwap, Finset.prod_singleton,
    kpUnramifiedRootCharacters_update_one hϖ H c hA hσ P i hχ, kpInverseTateFactor_character,
    Units.val_pow_eq_pow_val, rayUnit_val_of_le hr]

/-- Points of the ray with `1/2 ≤ r < 1` lie in the convergence chamber of the simple
    intertwiner. -/
theorem ray_mem_kpUnramifiedConvergenceChamber (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1)
    (hn0 : n ≠ 0) {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    Function.update (1 : Fin (s + 1) → ℂˣ) i.castSucc (rayUnit r) ∈
      kpUnramifiedConvergenceChamber hϖ P H c hA hσ (simpleSwap i) := by
  intro ij hij
  rw [permutationInversions_simpleSwap, Finset.mem_singleton] at hij
  subst hij
  rw [kpUnramifiedRootCharacters_update_one hϖ H c hA hσ P i hχ,
    Conductor.UnramifiedPrincipalSeries.character_uniformizer, Units.val_pow_eq_pow_val,
    rayUnit_val_of_le hr, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  exact pow_lt_one₀ (by linarith) hr1 hn0

end Cover

section Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- For a simple reflection, integrals for the coordinate measure on the lifted
    intertwining subgroup are integrals over the parameter of the upper power lift. -/
theorem integral_kpInversionMeasure_simpleSwap (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (μF : @Measure F (borel F))
    (φ : σ.Extension → ℂ) :
    ∫ a, φ a.val ∂(kpInversionMeasure D hn hg μF) =
      ∫ t, φ (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t) ∂μF := by
  let _ : MeasurableSpace F := borel F
  have hpi (inst₁ inst₂ : Fintype (InversionRoot (simpleSwap i))) :
      @Measure.pi _ (fun _ => F) inst₁ _ (fun _ => μF) =
        @Measure.pi _ (fun _ => F) inst₂ _ (fun _ => μF) := by
    rw [Subsingleton.elim inst₁ inst₂]
  refine (integral_kpInversionMeasure hg μF (fun a => φ a.val)).trans ?_
  rw [hpi _ Unique.fintype]
  have hmp := MeasurePreserving.symm _
    (measurePreserving_funUnique μF (InversionRoot (simpleSwap i)))
  refine (hmp.integral_comp' (fun X => φ (kpInversionLift σ hn (simpleSwap i) X))).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change φ (kpInversionLift σ hn (simpleSwap i) _) = _
  rw [kpInversionLift_simpleSwap]
  rfl

/-- Integrability for the coordinate measure of a simple reflection is integrability in
    the parameter of the upper power lift. -/
theorem integrable_kpInversionMeasure_simpleSwap (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (μF : @Measure F (borel F))
    (φ : σ.Extension → ℂ) :
    Integrable (fun a : kpIntertwiningSubgroup σ D hn g => φ a.val) (kpInversionMeasure D hn hg μF) ↔
      Integrable (fun t => φ (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t)) μF := by
  let _ : MeasurableSpace F := borel F
  have hpi (inst₁ inst₂ : Fintype (InversionRoot (simpleSwap i))) :
      @Measure.pi _ (fun _ => F) inst₁ _ (fun _ => μF) =
        @Measure.pi _ (fun _ => F) inst₂ _ (fun _ => μF) := by
    rw [Subsingleton.elim inst₁ inst₂]
  refine (integrable_kpInversionMeasure_iff hg μF (fun a => φ a.val)).trans ?_
  rw [hpi _ Unique.fintype]
  have hmp := MeasurePreserving.symm _
    (measurePreserving_funUnique μF (InversionRoot (simpleSwap i)))
  refine (hmp.integrable_comp_emb (g := fun X => φ (kpInversionLift σ hn (simpleSwap i) X))
    (MeasurableEquiv.measurableEmbedding _)).symm.trans ?_
  refine integrable_congr (Eventually.of_forall fun t => ?_)
  change φ (kpInversionLift σ hn (simpleSwap i) _) = _
  rw [kpInversionLift_simpleSwap]
  rfl

end Integral

section Expansion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- On the ray `(1, …, r, …, 1)` with `1/2 ≤ r < 1`, the regularized family is
    `(1 - rⁿ)` times the integral of `r^{e(t)} f(g⁻¹ ũ(t) x)`, where `e(t)` is the Iwasawa
    exponent of `g⁻¹ ũ(t) x` at the first position of the simple root. -/
theorem scalarValue_ray_eq_integral (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1)
    (hn0 : n ≠ 0) (μF : @Measure F (borel F)) (R : KPUnramifiedIntertwinerFamily hϖ hn P hg)
    (hR : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ (kpInversionMeasure D hn hg μF) R)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) {r : ℝ}
    (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    Integrable (fun t => (r : ℂ) ^ exponent hϖ (projection σ
        (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x)) i.castSucc *
          P.scalarValue hn f (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x))
      μF ∧
    ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P
        (Function.update 1 i.castSucc (rayUnit r))).weylTwist hg).scalarValue hn
        (R (Function.update 1 i.castSucc (rayUnit r))
          (P.unramifiedSectionEquiv hϖ hn (Function.update 1 i.castSucc (rayUnit r)) f)) x =
      (1 - (r : ℂ) ^ n) * ∫ t, (r : ℂ) ^ exponent hϖ (projection σ
        (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x)) i.castSucc *
          P.scalarValue hn f (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x)
          ∂μF := by
  set ζ : Fin (s + 1) → ℂˣ := Function.update 1 i.castSucc (rayUnit r) with hζ
  obtain ⟨I, hI, hRI⟩ :=
    hR.2 ζ (ray_mem_kpUnramifiedConvergenceChamber hϖ H c hA hσ P i hχ hn0 hr hr1)
  have hint := hI (P.unramifiedSectionEquiv hϖ hn ζ f) x
  have hpt (y : σ.Extension) :
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P ζ).scalarValue hn
          (P.unramifiedSectionEquiv hϖ hn ζ f) (g⁻¹ * y * x) =
        (r : ℂ) ^ exponent hϖ (projection σ (g⁻¹ * y * x)) i.castSucc *
          P.scalarValue hn f (g⁻¹ * y * x) := by
    refine (P.unramifiedSectionEquiv_scalarValue hϖ hn ζ f _).trans ?_
    congr 1
    change ((kpUnramifiedIwasawaMultiplier hϖ ζ (projection σ (g⁻¹ * y * x)) : ℂˣ) : ℂ) = _
    rw [hζ, kpUnramifiedIwasawaMultiplier_update_one, Units.val_zpow_eq_zpow_val,
      rayUnit_val_of_le hr]
  refine ⟨?_, ?_⟩
  · exact ((integrable_kpInversionMeasure_simpleSwap D hn i hg μF (fun y =>
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P ζ).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn ζ f) (g⁻¹ * y * x))).mp hint.1).congr
      (Eventually.of_forall fun t => hpt _)
  · rw [hRI]
    refine (show _ = kpIntertwiningRegularizingFactor ϖ (simpleSwap i)
        (kpUnramifiedRootCharacters hϖ P H c hA hσ ζ) *
          ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P ζ).weylTwist
            hg).scalarValue hn (I (P.unramifiedSectionEquiv hϖ hn ζ f)) x from rfl).trans ?_
    rw [kpIntertwiningRegularizingFactor_ray hϖ H c hA hσ P i hχ hr]
    refine congrArg _ (hint.2.trans ?_)
    refine (integral_kpInversionMeasure_simpleSwap D hn i hg μF (fun y =>
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P ζ).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn ζ f) (g⁻¹ * y * x))).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun t => hpt _)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem ord_neg_inv (t : Fˣ) : ord hϖ (-t⁻¹) = -ord hϖ t := by
  have h1 : ord hϖ (-1 : Fˣ) = 0 :=
    (Conductor.UnramifiedPrincipalSeries.ord_eq_zero_iff hϖ _).mpr (by simp)
  rw [show (-t⁻¹ : Fˣ) = -1 * t⁻¹ by simp, Conductor.UnramifiedPrincipalSeries.ord_mul, h1,
    zero_add, ord_inv]

/-- The tail of the simple intertwining integral. For `ord t` small enough,
    `f(g⁻¹ ũ(t) x) = f(γ_t x)` and the Iwasawa exponent of `g⁻¹ ũ(t) x` at the first position
    of the simple root is that of `x` minus `ord t`. -/
theorem exists_tail_eq (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    ∃ N : ℤ, ∀ t : Fˣ, ord hϖ t ≤ -N →
      exponent hϖ (projection σ
          (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x)) i.castSucc =
        exponent hϖ (projection σ x) i.castSucc - ord hϖ t ∧
      P.scalarValue hn f (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x) =
        P.scalarValue hn f (kpSimpleResidueChangeLift σ g i t * x) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hab := simpleSwap_castSucc_ne_succ i
  set U := kpTransvectionPowerLift σ hab with hUdef
  set L := kpTransvectionPowerLift σ hab.symm with hLdef
  obtain ⟨K, hK⟩ := P.scalarValue_exists_openSubgroup hn f
  let K' : OpenSubgroup σ.Extension :=
    K ⊓ (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s).comap (projection σ)
      D.continuous_projection
  have hL (a : F) : g⁻¹ * U a * g = L a := inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap σ hg a
  have hcont : Continuous fun a : F => x⁻¹ * (g⁻¹ * U a * g) * x :=
    ((continuous_const.mul ((continuous_const.mul
      (continuous_kpTransvectionPowerLift_simple σ hn D i)).mul continuous_const)).mul
        continuous_const)
  have hU0 : U 0 = 1 := by
    rw [hUdef, kpTransvectionPowerLift_eq_kpUpperUnipotentLift σ hn Fin.castSucc_lt_succ]
    have h1 : (⟨transvectionUnit i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne 0,
        transvectionUnit_mem_upperUnipotent Fin.castSucc_lt_succ 0⟩ : upperUnipotent (s + 1) F) =
          1 := by
      apply Subtype.ext
      apply Units.ext
      simp [transvectionUnit, Matrix.transvection]
    rw [h1, map_one]
  have hmem : (fun a : F => x⁻¹ * (g⁻¹ * U a * g) * x) ⁻¹' (K' : Set σ.Extension) ∈
      𝓝 (0 : F) := by
    refine (K'.isOpen.preimage hcont).mem_nhds ?_
    change x⁻¹ * (g⁻¹ * U 0 * g) * x ∈ K'
    rw [hU0, mul_one, inv_mul_cancel, mul_one, inv_mul_cancel]
    exact one_mem K'
  obtain ⟨N, hN⟩ := exists_ord_mem_of_mem_nhds_zero hϖ hmem
  refine ⟨N, fun t ht => ?_⟩
  have hk : x⁻¹ * (g⁻¹ * U ((t⁻¹ : Fˣ) : F) * g) * x ∈ K' :=
    hN t⁻¹ (by rw [ord_inv]; omega)
  set k := x⁻¹ * (g⁻¹ * U ((t⁻¹ : Fˣ) : F) * g) * x with hkdef
  have hgauss := inv_mul_kpTransvectionPowerLift_eq σ hn hg t
  have hdec : g⁻¹ * U t * x =
      U ((t⁻¹ : Fˣ) : F) * (kpSimpleResidueChangeLift σ g i t * x) * k := by
    have h' : g⁻¹ * U (t : F) = U ((t⁻¹ : Fˣ) : F) * kpSimpleResidueChangeLift σ g i t *
        L ((t⁻¹ : Fˣ) : F) := by
      rw [Units.val_inv_eq_inv_val]
      exact hgauss
    rw [h', hkdef, hL]
    group
  have hk1 : k ∈ K := hk.1
  have hk2 : projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s :=
    hk.2
  refine ⟨?_, ?_⟩
  · rw [hdec, map_mul, map_mul, map_mul,
      GeneralLinear.Iwasawa.exponent_mul_integral hϖ _ hk2,
      GeneralLinear.Iwasawa.exponent_unipotent_mul hϖ _ (by
        rw [hUdef, projection_kpTransvectionPowerLift σ hn]
        exact transvectionUnit_mem_upperUnipotent Fin.castSucc_lt_succ _),
      projection_kpSimpleResidueChangeLift σ hn g i t hg, exponent_diagonalUnits_mul_eq hϖ]
    simp only [ite_true]
    rw [ord_neg_inv hϖ t]
    ring
  · refine (congrArg (P.scalarValue hn f) hdec).trans ?_
    refine (hK ⟨k, hk1⟩ _).trans ?_
    exact P.scalarValue_unipotent_mul hn f
      (kpTransvectionPowerLift_mem_kpWhittakerSubgroup σ hn D Fin.castSucc_lt_succ _) _

/-- The scaling law of the residue integrand: `f(γ_{wⁿ t} x) = |w|^{-n} f(γ_t x)` when
    the root power character of the simple root is trivial. -/
theorem scalarValue_kpSimpleResidueChangeLift_pow_mul (P : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1) :
    letI := D.topology
    ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension) (w t : Fˣ),
      P.scalarValue hn f (kpSimpleResidueChangeLift σ g i (w ^ n * t) * x) =
        ((absF w : ℂ) ^ n)⁻¹ * P.scalarValue hn f (kpSimpleResidueChangeLift σ g i t * x) := by
  classical
  intro f x w t
  have hab := simpleSwap_castSucc_ne_succ i
  set m := kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.succ i.castSucc w) with hm
  have hγ := kpSimpleResidueChangeLift_pow_mul σ H c hA hσ hn hg w t
  have hmS : m.val ∈ P.subgroup := P.maximal.center_le m.property
  have hω : (P.character ⟨m.val, hmS⟩ : ℂ) = 1 := by
    have h1 : P.character ⟨m.val, hmS⟩ =
        kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc w := rfl
    rw [h1, kpRootPowerCharacter_swap, hχ]
    simp
  have hproj : projection σ m.val.val =
      diagonalUnits (kpRootDiagonal i.castSucc i.succ ((w ^ n)⁻¹)) := by
    have h1 : projection σ m.val.val =
        diagonalUnits (kpRootDiagonal i.succ i.castSucc w ^ n) := projection_sectionMap σ _
    rw [h1]
    congr 1
    funext k
    rw [Pi.pow_apply, kpRootDiagonal_apply hab.symm, kpRootDiagonal_apply hab]
    by_cases ha : k = i.castSucc
    · subst ha
      simp [hab]
    · by_cases hb : k = i.succ
      · subst hb
        simp [hab.symm]
      · simp [ha, hb]
  have hmod := kpTorusModulus_of_kpRootDiagonal σ hn D m.val ((w ^ n)⁻¹) hproj
  have hhalf : (((kpTorusHalfModulus σ D hn m.val : NNReal) : ℝ) : ℂ) = ((absF w : ℂ) ^ n)⁻¹ := by
    rw [kpTorusHalfModulus_val, hmod, NNReal.sqrt_sq]
    have h2 : (((LocalFieldData.ofInstances F).normalizedAbsUnits ((w ^ n)⁻¹) : NNReal) : ℝ) =
        absF (((w ^ n)⁻¹ : Fˣ) : F) := by
      rw [LocalFieldData.normalizedAbsUnits_coe,
        BaseChange.GeneralLinearActual.normalizedAbs_ofInstances]
    rw [h2, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_inv₀, map_pow]
    push_cast
    rfl
  have step1 : P.scalarValue hn f (kpSimpleResidueChangeLift σ g i (w ^ n * t) * x) =
      P.scalarValue hn f (m.val.val * (kpSimpleResidueChangeLift σ g i t * x)) :=
    congrArg (P.scalarValue hn f) (by rw [hγ, mul_assoc])
  have step2 := P.scalarValue_torus_mul hn f m.val (kpSimpleResidueChangeLift σ g i t * x)
  have step3 := (congrArg (f.val.val (kpSimpleResidueChangeLift σ g i t * x)).val.val
    (mul_one m.val).symm).trans
      (P.equivariantFunction_mul (f.val.val (kpSimpleResidueChangeLift σ g i t * x)).val
        ⟨m.val, hmS⟩ 1)
  refine step1.trans (step2.trans ?_)
  refine (congrArg₂ (· * ·) hhalf step3).trans ?_
  exact congrArg _ ((congrArg (· * _) hω).trans (one_mul _))

/-- **Residue expansion.** If the root power character of the simple root is trivial, the
    pole-cleared simple intertwiner realized by Laurent continuation has scalar values
    `μ_F(𝒪^{×n}) Σ_ξ |ξ| f(γ_ξ x)` over representatives `ξ` of `Fˣ / Fˣⁿ`. -/
theorem scalarValue_regularizedIntertwiner_simpleSwap (P : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1)
    (R : Finset Fˣ) (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F), μF.IsAddHaarMeasure →
    ∀ (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)),
      IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) g μ →
      ∀ J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
        IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg μ J →
        ∀ (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension),
          (P.weylTwist hg).scalarValue hn (J f) x =
            (μF.real (unitPowerSet F n) : ℂ) *
              ∑ ξ ∈ R, (absF ξ : ℂ) * P.scalarValue hn f (kpSimpleResidueChangeLift σ g i ξ * x) := by
  intro μF hμF μ hμ J hJ f x
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  have _ := hμF
  let _ : TopologicalSpace σ.Extension := D.topology
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  obtain rfl := eq_kpInversionMeasure hg μF μ hμ
  obtain ⟨Rf, hRf, rfl⟩ := hJ
  obtain ⟨p, hp⟩ := hRf.1 f x
  obtain ⟨N, hN⟩ := exists_tail_eq hn hϖ P i hg f x
  set U := kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) with hUdef
  have hh₁ : Continuous fun t : F => P.scalarValue hn f (g⁻¹ * U t * x) :=
    (P.continuous_scalarValue hn f).comp ((continuous_const.mul
      (continuous_kpTransvectionPowerLift_simple σ hn D i)).mul continuous_const)
  have hlim := tendsto_residue_integral hϖ μF hn R hR
    (fun t : F => P.scalarValue hn f (g⁻¹ * U t * x)) hh₁
    (fun t : F => exponent hϖ (projection σ (g⁻¹ * U t * x)) i.castSucc)
    (fun ξ : Fˣ => P.scalarValue hn f (kpSimpleResidueChangeLift σ g i ξ * x)) N
    (exponent hϖ (projection σ x) i.castSucc)
    (fun t ht => (hN t ht).1) (fun t ht => (hN t ht).2)
    (fun w t => scalarValue_kpSimpleResidueChangeLift_pow_mul hn H c hA hσ P i hg hχ f x w t)
    (fun r hr hr1 => (scalarValue_ray_eq_integral hn hϖ H c hA hσ P i hg hχ hn0 μF Rf hRf f x
      hr hr1).1)
  have heq : (fun r : ℝ => (1 - (r : ℂ) ^ n) * ∫ t, (r : ℂ) ^ exponent hϖ
        (projection σ (g⁻¹ * U t * x)) i.castSucc * P.scalarValue hn f (g⁻¹ * U t * x) ∂μF) =ᶠ[𝓝[<] 1]
      (fun r : ℝ => finiteLaurentEvaluation (Function.update 1 i.castSucc (rayUnit r)) p) := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    rw [← hp]
    exact (scalarValue_ray_eq_integral hn hϖ H c hA hσ P i hg hχ hn0 μF Rf hRf f x
      hr.1.le hr.2).2.symm
  have hval := tendsto_nhds_unique (hlim.congr' heq)
    (tendsto_finiteLaurentEvaluation_ray i.castSucc p)
  refine (scalarValue_kpUnramifiedIntertwinerAtOne hn hϖ P hg Rf f x).trans ?_
  rw [hp 1, ← hval]

end Expansion

end Langlands.KazhdanPatterson
