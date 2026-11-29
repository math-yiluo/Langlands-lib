import Langlands.AllField.Group.GL.UnramifiedCharacter
import Langlands.AllField.LocalField.SmoothCharacterNormProof
import Langlands.BaseChange.ScalarOrderWindowQuotient
import Langlands.BaseChange.SupercuspidalCutoffCoefficient
import Langlands.BaseChange.SupercuspidalWindowSchurOrthogonalityStatement
import Langlands.Group.GL.LocalFieldTopology
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.CompactCoefficient.CompactFormalDegreeProof
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Transfer.StabilizerProof
import Langlands.Representation.Twist.SmoothPartDefinitions
import Langlands.Representation.Twist.SubquotientProof

/-!
# Schur orthogonality on the determinant window

Twist by a character of the norm determinant order so that the powers of a scalar
uniformizer act trivially. Apply the compact-coefficient formal degree on the quotient
by those powers, with Haar measure obtained by restriction to the determinant window.
The character factors in the coefficient and the action cancel.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory _root_.Topology Langlands.HarmonicAnalysis
open Langlands.Renard.CompactRepresentation

universe u v uW

open SupercuspidalCutoff (detOrd)

section NormOrder

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (E : Type v) [Field E] [Algebra F E]

/-- The order of the field norm of a unit, in multiplicative notation. -/
private def orderOfNorm : Eˣ →* Multiplicative ℤ :=
  (Plancherel.fieldOrderUnits F).comp (Units.map (Algebra.norm F : E →* F))

private theorem orderOfNorm_toAdd (a : Eˣ) :
    (orderOfNorm F E a).toAdd = (LocalFieldData.ofInstances F).ord (Algebra.norm F (a : E)) :=
  Plancherel.fieldOrderUnits_toAdd F _

variable [Module.Finite F E]

private theorem orderOfNorm_algebraMap (a : Fˣ) :
    (orderOfNorm F E (Units.map (algebraMap F E : F →* E) a)).toAdd =
      (Module.finrank F E : ℤ) * (LocalFieldData.ofInstances F).ord (a : F) := by
  rw [orderOfNorm_toAdd]
  change (LocalFieldData.ofInstances F).ord (Algebra.norm F (algebraMap F E (a : F))) = _
  rw [Algebra.norm_algebraMap, ← zpow_natCast, LocalFieldData.ord_zpow]

variable [TopologicalSpace E] [IsModuleTopology F E]

private theorem isLocallyConstant_orderOfNorm : IsLocallyConstant (orderOfNorm F E) :=
  (Plancherel.fieldOrderUnits_isLocallyConstant F).comp_continuous
    ((continuous_algebraNorm_of_isModuleTopology (F := F) (E := E)).units_map
      (Algebra.norm F : E →* F))

/-- The norm order is a nonzero multiple of the extension field's normalized order. -/
private theorem exists_orderOfNorm_scale [ValuativeRel E] [IsNonarchimedeanLocalField E] :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ a : Eˣ,
      (orderOfNorm F E a).toAdd = (LocalFieldData.ofInstances E).ord (a : E) * c := by
  let T := LocalFieldData.ofInstances E
  let N := orderOfNorm F E
  let K := T.ordUnits.ker
  -- The homomorphism has finite image on the compact valuation-ring units.
  have hcompact : IsCompact (K : Set Eˣ) := by
    change IsCompact {a : Eˣ | T.ord (a : E) = 0}
    simp only [T.ord_eq_zero_iff_normalizedAbs]
    exact T.isCompact_normalizedAbs_eq_one_units
  have hfinite := (hcompact.image (isLocallyConstant_orderOfNorm F E).continuous).finite_of_discrete
  have htrivial (a : Eˣ) (ha : a ∈ K) : N a = 1 := by
    apply IsOfFinOrder.eq_one'
    apply finite_powers.mp
    refine hfinite.subset ?_
    intro b hb
    obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff b (N a)).mp hb
    exact ⟨a ^ j, K.pow_mem ha j, map_pow N a j⟩
  have hscale (a : Eˣ) :
      (N a).toAdd = T.ord (a : E) * (N T.uniformizerUnit).toAdd := by
    let j := T.ord (a : E)
    let t := a * T.uniformizerUnit ^ (-j)
    have ht : t ∈ K := by
      change (T.ordUnits (a * T.uniformizerUnit ^ (-j))).toAdd = 0
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow,
        T.ordUnits_apply, T.ordUnits_apply, T.uniformizerUnit_val, T.ord_uniformizer]
      simp [j]
    have ha : a = t * T.uniformizerUnit ^ j := by
      change a = (a * T.uniformizerUnit ^ (-j)) * T.uniformizerUnit ^ j
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    calc
      (N a).toAdd = (N (t * T.uniformizerUnit ^ j)).toAdd := congrArg (fun b => (N b).toAdd) ha
      _ = _ := by rw [map_mul, htrivial t ht, one_mul, map_zpow, Int.toAdd_zpow, mul_comm]
  refine ⟨(N T.uniformizerUnit).toAdd, ?_, hscale⟩
  intro hzero
  let TF := LocalFieldData.ofInstances F
  let a := Units.map (algebraMap F E : F →* E) TF.uniformizerUnit
  have ha : (N a).toAdd = (Module.finrank F E : ℤ) := by
    rw [show (N a).toAdd = (orderOfNorm F E a).toAdd from rfl, orderOfNorm_algebraMap,
      TF.uniformizerUnit_val, TF.ord_uniformizer, mul_one]
  have hd := hscale a
  rw [ha, hzero, mul_zero] at hd
  have hdegree : (Module.finrank F E : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'
  exact hdegree hd

end NormOrder

private theorem isSmoothVector_comp_quotient_iff {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (A : Subgroup G) [A.Normal]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (G ⧸ A) W) (w : W) :
    IsSmoothVector (ρ.comp (QuotientGroup.mk' A)) w ↔ IsSmoothVector ρ w := by
  rw [isSmoothVector_iff_isOpen_stabilizer, isSmoothVector_iff_isOpen_stabilizer]
  change IsOpen ((QuotientGroup.mk : G → G ⧸ A) ⁻¹' (ρ.stabilizer w : Set (G ⧸ A))) ↔ _
  exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage

/-- Windowed inverse coefficients act by a common nonzero scalar times the
rank-one endomorphism determined by the vector and the smooth linear form. -/
theorem supercuspidalWindowSchurOrthogonality :
    SupercuspidalWindowSchurOrthogonalityStatement.{u, v, uW} := by
  classical
  intro F _ _ _ _ E _ _ _ _ _ _ n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := generalLinear_t2Space_of_finite F E (k + 1)
  have := generalLinear_locallyCompactSpace_of_finite F E (k + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite F E (k + 1)
  let : MeasurableSpace (GeneralLinear (k + 1) E) := borel _
  have : BorelSpace (GeneralLinear (k + 1) E) := ⟨rfl⟩
  intro W _ _ τ hτ hirr μ _
  let G := GeneralLinear (k + 1) E
  let m := (k + 1) * Module.finrank F E
  have hm : 0 < m := Nat.mul_pos hn Module.finrank_pos
  let TF := LocalFieldData.ofInstances F
  let o : G →* Multiplicative ℤ :=
    (orderOfNorm F E).comp GeneralLinear.determinant
  have ho : IsLocallyConstant fun g => (o g).toAdd :=
    ((isLocallyConstant_orderOfNorm F E).comp_continuous
      Matrix.GeneralLinearGroup.continuous_det).comp Multiplicative.toAdd
  let aF := Units.map (algebraMap F E : F →* E) TF.uniformizerUnit
  let z : G := GeneralLinear.scalar aF
  have haF : (orderOfNorm F E aF).toAdd = (Module.finrank F E : ℤ) := by
    change (orderOfNorm F E (Units.map (algebraMap F E : F →* E) TF.uniformizerUnit)).toAdd = _
    rw [orderOfNorm_algebraMap, TF.uniformizerUnit_val, TF.ord_uniformizer, mul_one]
  have hz : (o z).toAdd = (m : ℤ) := by
    change (orderOfNorm F E (Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin (k + 1)) aF))).toAdd =
        (((k + 1) * Module.finrank F E : ℕ) : ℤ)
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow,
      toAdd_pow, haF, nsmul_eq_mul, Nat.cast_mul]
  have hzpos : 0 < (o z).toAdd := by
    rw [hz]
    exact_mod_cast hm
  have hzcentral : z ∈ Subgroup.center G := (GeneralLinear.scalarToCenter aF).property
  let A := Subgroup.zpowers z
  have : A.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzcentral)
  let Q := G ⧸ A
  let p : G →* Q := QuotientGroup.mk' A
  have hp : Continuous p := QuotientGroup.continuous_mk
  have hpsurj : Function.Surjective p := QuotientGroup.mk_surjective
  let S := scalarOrderWindow o z
  have hS : IsOpen S := ho _
  let e : S ≃ₜ Q := scalarOrderWindowHomeomorph o z ho hzpos
  have hb (g : G) : determinantWindow F m g = S.indicator 1 g := by
    have hS_eq : S = {g : G | TF.ord (Algebra.norm F (GeneralLinear.determinant g : E)) ∈
        Set.Ico 0 (m : ℤ)} := by
      ext y
      change (orderOfNorm F E (GeneralLinear.determinant y)).toAdd ∈ Set.Ico 0 (o z).toAdd ↔ _
      rw [orderOfNorm_toAdd, hz]
      rfl
    rw [hS_eq]
    rfl
  let := LocalField.FiniteExtension.valuativeRel F E
  have := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  obtain ⟨cE, hcE, hscale⟩ := exists_orderOfNorm_scale F E
  have horder (g : G) : (o g).toAdd = detOrd g * cE := hscale (GeneralLinear.determinant g)
  have hlevels : Set.Finite {j : ℤ | j * cE ∈ Set.Ico 0 (m : ℤ)} :=
    (Set.finite_Ico _ _).preimage (fun _ _ _ _ h => mul_right_cancel₀ hcE h)
  have : SecondCountableTopology G :=
    LocalFieldTopology.generalLinear_secondCountableTopology E (k + 1)
  have : μ.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μ (RankinSelberg.generalLinearHaar E k)]
    infer_instance
  have : T2Space Q := e.t2Space
  have : TotallyDisconnectedSpace Q := e.totallyDisconnectedSpace
  have : LocallyCompactSpace Q := inferInstanceAs (LocallyCompactSpace (G ⧸ A))
  have : SecondCountableTopology Q := inferInstanceAs (SecondCountableTopology (G ⧸ A))
  let : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  let ν := scalarOrderWindowQuotientMeasure o z μ
  have hν := scalarOrderWindowQuotientMeasure_isHaar o z μ ho hzpos
  have : ν.IsHaarMeasure := hν.1
  have : ν.IsMulRightInvariant := hν.2
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  obtain ⟨ω, ⟨_, hω⟩, -⟩ := admissibleSchur_centralCharacter τ hτ.1 hirr
  let c : ℂˣ := ω ⟨z, hzcentral⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (↑c⁻¹ : ℂ) hm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at ha
    exact c⁻¹.ne_zero ha.symm
  let aUnit := Units.mk0 a ha0
  let χ : G →* ℂˣ :=
    { toFun := fun g => aUnit ^ (o g).toAdd
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul]; exact zpow_add aUnit _ _ }
  have hχ : IsOpen (χ.ker : Set G) := (ho.comp (aUnit ^ ·)) {1}
  have hχz : χ z = c⁻¹ := by
    apply Units.ext
    change (↑(aUnit ^ (o z).toAdd) : ℂ) = _
    rw [hz, zpow_natCast, Units.val_pow_eq_pow_val]
    exact ha
  have htrivial : A ≤ (twist χ τ).ker := by
    refine Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr ?_)
    ext w
    change (χ z : ℂ) • τ z w = w
    rw [hχz, hω ⟨z, hzcentral⟩ w]
    change (↑c⁻¹ : ℂ) • (c : ℂ) • w = w
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  let ρ : Representation ℂ Q W := QuotientGroup.lift A (twist χ τ) htrivial
  have hρ (g : G) : ρ (p g) = twist χ τ g := rfl
  have hστ : IsSmooth (twist χ τ) := (isSmooth_twist_iff χ τ hχ).mpr hτ.1.1
  have hs : IsSmooth ρ := fun w => (isSmoothVector_comp_quotient_iff A ρ w).mp (hστ w)
  let π := SmoothRep.of ρ hs
  have hπirr : π.IsIrreducible := (CuspidalSupport.isIrreducible_comp_iff ρ p hpsurj).mp
    ((isIrreducible_twist_iff χ τ).mpr hirr)
  have hdual : ρ.dual.comp p = (twist χ τ).dual := by
    ext g ℓ w
    change ℓ (ρ (p g)⁻¹ w) = ℓ (twist χ τ g⁻¹ w)
    rw [← map_inv, hρ]
  have hdualSmooth (ℓ : Module.Dual ℂ W) :
      IsSmoothVector ρ.dual ℓ ↔ IsSmoothVector (twist χ τ).dual ℓ := by
    rw [← hdual, isSmoothVector_comp_quotient_iff]
  let ed := smoothContragredientTwistEquiv χ τ hχ
  -- Only finitely many ordinary determinant levels meet the norm determinant window.
  have hcoeff (w : W) (ℓ : Module.Dual ℂ W) (hℓ : IsSmoothVector ρ.dual ℓ) :
      HasCompactSupport (fun q : Q => ℓ (ρ q⁻¹ w)) := by
    let ℓG : SmoothDual τ := ed ⟨ℓ, (hdualSmooth ℓ).mp hℓ⟩
    let f (j : ℤ) := (PeriodicWindow.levelSet detOrd j).indicator
      (SupercuspidalCutoff.coeff τ ℓ w)
    have hc (j : ℤ) : HasCompactSupport (f j) :=
      SupercuspidalCutoff.hasCompactSupport_levelSet_coeff τ ℓ hn hτ ℓG.property w j
    refine HasCompactSupport.of_support_subset_isCompact
      ((hlevels.isCompact_biUnion fun j _ => (hc j).isCompact).image hp) ?_
    intro q hq
    let g : S := e.symm q
    have hg : p g.val = q := e.apply_symm_apply q
    refine ⟨g.val, Set.mem_iUnion₂.mpr ⟨detOrd g.val, ?_, subset_tsupport _ ?_⟩, hg⟩
    · change detOrd g.val * cE ∈ Set.Ico 0 (m : ℤ)
      rw [← horder, ← hz]
      exact g.property
    change (PeriodicWindow.levelSet detOrd (detOrd g.val)).indicator
      (SupercuspidalCutoff.coeff τ ℓ w) g.val ≠ 0
    rw [Set.indicator_of_mem (show g.val ∈ PeriodicWindow.levelSet detOrd (detOrd g.val)
      from rfl)]
    intro hval
    change ℓ (τ g.val⁻¹ w) = 0 at hval
    apply hq
    change ℓ (ρ q⁻¹ w) = 0
    rw [← hg, ← map_inv, hρ]
    change ℓ ((χ g.val⁻¹ : ℂ) • τ g.val⁻¹ w) = 0
    rw [map_smul, hval, smul_zero]
  have hcompact : HasCompactSmoothDualCoefficients ρ := fun w ℓ hℓ => by
    change HasCompactSupport (fun q : Q => ℓ (ρ q w))
    have h := (hcoeff w ℓ hℓ).comp_homeomorph (Homeomorph.inv Q)
    change HasCompactSupport (fun q : Q => ℓ (ρ (q⁻¹)⁻¹ w)) at h
    have heq : (fun q : Q => ℓ (ρ (q⁻¹)⁻¹ w)) = fun q : Q => ℓ (ρ q w) := by
      funext q
      exact congrArg (fun r : Q => ℓ (ρ r w)) (inv_inv q)
    rwa [heq] at h
  obtain ⟨hfunctions, -, d, hd, hdegree⟩ :=
    (compactFormalDegree.{v, uW}).2.1 Q ν π hπirr hcompact
  refine ⟨d, hd, ?_⟩
  intro w ℓ φ hφ x
  let ℓQ : SmoothDual ρ :=
    ⟨ℓ.val, (hdualSmooth ℓ.val).mpr (ed.symm ℓ).property⟩
  obtain ⟨f, hf⟩ := hfunctions w ℓQ
  let f0 : SchwartzBruhat Q := f
  have hf0 (q : Q) : f0 q = ℓ.val (ρ q⁻¹ w) := hf q
  have hdegree' : Hecke.integratedAction ν ρ hs f0 x = (d * ℓ.val x) • w :=
    hdegree w ℓQ f hf x
  rw [← hdegree']
  -- Compare the integrated actions after applying each algebraic linear form.
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero, Hecke.integratedAction_dual, Hecke.integratedAction_dual]
  have hloc : IsLocallyConstant (fun q : Q => f0 q * L (ρ q x)) :=
    f0.locallyConstant.comp₂ (matrixCoefficient_isLocallyConstant ρ L x (hs x)) (· * ·)
  change _ = ∫ q, f0 q * L (ρ q x) ∂(μ.restrict S).map p
  rw [integral_map hp.measurable.aemeasurable hloc.continuous.aestronglyMeasurable,
    ← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  filter_upwards with g
  have hprod : f0 (p g) * L (ρ (p g) x) = ℓ.val (τ g⁻¹ w) * L (τ g x) := by
    rw [hf0, ← map_inv, hρ, hρ]
    change ℓ.val ((χ g⁻¹ : ℂ) • τ g⁻¹ w) * L ((χ g : ℂ) • τ g x) = _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
      ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
  rw [hφ, hb]
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Pi.one_apply, one_mul, hprod]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul, zero_mul]

end Langlands.BaseChange
