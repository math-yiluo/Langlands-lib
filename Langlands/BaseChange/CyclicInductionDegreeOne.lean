import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.CyclicInductionNormalization
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.SphericalHeckeFieldPullback
import Langlands.BaseChange.WeylDiscriminantEigenvalues

/-! # The degree-one case of the cyclic induction fundamental lemma -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified Langlands.JacquetLanglands
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula _root_.Topology

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance inductionDegreeOneLocallyCompact {p : ℕ} [Fact p.Prime]
    (K : PadicField.{w} p) (n : ℕ) : LocallyCompactSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K.Carrier n

local instance inductionDegreeOneSecondCountable {p : ℕ} [Fact p.Prime]
    (K : PadicField.{w} p) (n : ℕ) : SecondCountableTopology (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology K.Carrier n

private theorem weylDiscriminant_reindex_finCongr {K : Type*} [Field K] {n l : ℕ}
    (h : n = l) (g : GeneralLinear n K) :
    weylDiscriminant (GeneralLinear.reindex (R := K) (finCongr h) g) = weylDiscriminant g := by
  subst l
  have hg : GeneralLinear.reindex (R := K) (finCongr (rfl : n = n)) g = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hg]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier] in
private theorem degreeOne_restrictionEmbedding_eq
    (e : F.Carrier ≃ₐ[Padic p] E.Carrier) (he : ∀ a, e a = algebraMap F.Carrier E.Carrier a)
    {n : ℕ} (h : n = n * 1) (b : Module.Basis (Fin 1) F.Carrier E.Carrier)
    (g : GeneralLinear n E.Carrier) :
    (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).symm (restrictionEmbedding b n g) =
      Matrix.GeneralLinearGroup.map e.symm.toRingHom g := by
  let r : Fin n × Fin 1 ≃ Fin (n * 1) := finProdFinEquiv
  have hr (i : Fin n) : r.symm (finCongr h i) = (i, 0) := by
    apply r.injective
    rw [r.apply_symm_apply]
    apply Fin.ext
    simp [r, finProdFinEquiv]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (Algebra.leftMulMatrix b (g.val (r.symm (finCongr h i)).1 (r.symm (finCongr h j)).1))
    (r.symm (finCongr h i)).2 (r.symm (finCongr h j)).2 = e.symm (g.val i j)
  rw [hr, hr]
  have he' : algebraMap F.Carrier E.Carrier (e.symm (g.val i j)) = g.val i j :=
    (he _).symm.trans (e.apply_symm_apply _)
  have hMatrix := (Algebra.leftMulMatrix b).commutes (e.symm (g.val i j))
  rw [he'] at hMatrix
  rw [hMatrix]
  simp [Matrix.algebraMap_eq_diagonal]

/-- The degree-one case of the cyclic induction matching statement, with the original
spherical functions and measures after rank reindexing. -/
def CyclicInductionDegreeOneStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (rG rH : ℕ) (hn : rG + 1 = (rH + 1) * 1),
    IsCyclicAlgebra σ 1 →
    ∀ κ : F.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (bas : Module.Basis (Fin 1) F.Carrier E.Carrier) (e₀ : E.Carrier), e₀ ≠ 0 →
    ∀ b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH,
      IsUnramifiedInductionHeckeHom F E 1 rG rH b →
    ∀ φ : SphericalHeckeAlgebra F rG,
      AreKappaMatching bas κ σ e₀
        (Measure.map
          (Units.mapEquiv (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv)
          (sphericalHaar F rG))
        (sphericalHaar E rH)
        (⇑φ ∘ (Units.mapEquiv
          (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv).symm)
        ⇑(b φ)

set_option maxHeartbeats 2500000 in
theorem cyclicInductionDegreeOne : CyclicInductionDegreeOneStatement.{u, v} := by
  classical
  intro p _ F E _ _ _ σ rG rH hn hσ κ hκ bas e₀ he₀ b hb φ
  have hRanks : rG = rH := Nat.add_right_cancel (hn.trans (Nat.mul_one _))
  subst rG
  have hσ₀ : σ = 1 := by simpa only [pow_one] using hσ.pow_eq_one
  let e : F.Carrier ≃ₐ[Padic p] E.Carrier :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom (Padic p) F.Carrier E.Carrier)
      ⟨(algebraMap F.Carrier E.Carrier).injective,
        fun x => hσ.2.2.2.2 x (by simp only [hσ₀, AlgEquiv.one_apply])⟩
  have he (a : F.Carrier) : e a = algebraMap F.Carrier E.Carrier a := rfl
  have heN (a : F.Carrier) : Algebra.norm F.Carrier (e a) = a := by
    rw [he, Algebra.norm_algebraMap, hσ.2.1, pow_one]
  have hκ₁ (a : F.Carrierˣ) : κ a = 1 := by
    rw [← MonoidHom.mem_ker, hκ]
    refine ⟨Units.map e.toRingHom.toMonoidHom a, ?_⟩
    apply Units.ext
    exact heN (a : F.Carrier)
  have hb' : IsUnramifiedBaseChangeHom E F 1 rH b := by
    intro s ωE ωF hE hF
    rw [Eigenvalues.power_one] at hF
    exact hb s s ωF ωE (by rw [Polynomial.expand_one]) hF hE
  have hbTransport := (isUnramifiedBaseChangeHom_one_iff E F e.symm rH).mp hb'
  let ρ := GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr hn)
  let η := padicMatrixFieldEquiv E F e.symm (rH + 1)
  let ι := η.trans ρ
  have hι (g : GeneralLinear (rH + 1) E.Carrier) : ι g = restrictionEmbedding bas (rH + 1) g := by
    apply ρ.symm.injective
    rw [show ρ.symm (ι g) = η g from ρ.symm_apply_apply _]
    exact (degreeOne_restrictionEmbedding_eq F E e he hn bas g).symm
  have hAmbient : Measure.map ι (sphericalHaar E rH) = Measure.map ρ (sphericalHaar F rH) := by
    change Measure.map (ρ ∘ η) (sphericalHaar E rH) = _
    have hMap := (Measure.map_map (μ := sphericalHaar E rH)
      (g := (ρ : _ → _)) (f := (η : _ → _)) ρ.continuous.measurable η.continuous.measurable).symm
    exact hMap.trans (congrArg (Measure.map (ρ : _ → _))
      (padicMatrixFieldEquiv_measurePreserving E F e.symm rH).map_eq)
  intro γ hγ μTH _ _ μTG _ _ νH νG hνH hνG hμ
  let g := restrictionEmbedding bas (rH + 1) γ
  have hig : ι γ = g := hι γ
  have hDisc : weylDiscriminant g = Algebra.norm F.Carrier (weylDiscriminant γ) := by
    rw [← hig]
    change weylDiscriminant (GeneralLinear.reindex (R := F.Carrier) (finCongr hn) (η γ)) = _
    rw [weylDiscriminant_reindex_finCongr]
    change weylDiscriminant (Matrix.GeneralLinearGroup.map e.symm.toRingHom γ) = _
    rw [← map_weylDiscriminant]
    exact (heN (e.symm (weylDiscriminant γ))).symm.trans
      (congrArg (Algebra.norm F.Carrier) (e.apply_symm_apply (weylDiscriminant γ)))
  let C := glCentralizer γ
  let D := glCentralizer g
  let T : WeylTorus F.Carrier ((rH + 1) * 1) := ⟨D, g, hγ, rfl⟩
  have hgC : g ∈ glCentralizer g := by
    rw [glCentralizer_eq_centralizer]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hDisc₀ : weylDiscriminant g ≠ 0 := T.weylDiscriminant_ne_zero ⟨⟨g, hgC⟩, hγ⟩
  have hPos : 0 < LocalField.residueNormalizedAbsoluteValue F.Carrier (weylDiscriminant g) :=
    (LocalField.residueNormalizedAbsoluteValue F.Carrier).pos_iff.mpr hDisc₀
  have hFactor₁ : inductionTransferFactorOne bas γ = 1 := by
    unfold inductionTransferFactorOne
    change Real.sqrt (LocalField.residueNormalizedAbsoluteValue F.Carrier (weylDiscriminant g)) /
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F.Carrier
        (Algebra.norm F.Carrier (weylDiscriminant γ))) = 1
    rw [← hDisc, div_self (Real.sqrt_pos.2 hPos).ne']
  have hFactor₂ : inductionTransferFactorTwo κ σ 1 e₀ γ = 1 := by
    have hr : cyclicResultantProduct σ 1 γ = 1 := by
      simp [cyclicResultantProduct]
    have he' : e.symm e₀ ≠ 0 := (map_ne_zero _).mpr he₀
    have hx : ∃ a : F.Carrierˣ, algebraMap F.Carrier E.Carrier (a : F.Carrier) =
        e₀ * cyclicResultantProduct σ 1 γ := by
      refine ⟨Units.mk0 (e.symm e₀) he', ?_⟩
      rw [hr, mul_one, Units.val_mk0, ← he, e.apply_symm_apply]
    rw [inductionTransferFactorTwo, dite_eq_left hx, hκ₁, Circle.coe_one]
  have hC (x : GeneralLinear (rH + 1) E.Carrier) : ι x ∈ D ↔ x ∈ C := by
    change (ι x)⁻¹ * g * ι x = g ↔ x⁻¹ * γ * x = γ
    rw [← hig, ← map_inv, ← map_mul, ← map_mul, ι.injective.eq_iff]
  let eC := restrictionCentralizerContinuousMulEquiv F E bas γ hγ
  let eQ : LeftQuotient C ≃ₜ LeftQuotient D :=
    Homeomorph.Quotient.congr ι.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ C ↔ ι y * (ι x)⁻¹ ∈ D
      rw [← map_inv, ← map_mul, hC])
  have hCApply (c : C) : (eC c).val = ι c.val := (hι c.val).symm
  have hTG : Measure.map eC μTH = μTG :=
    centralizerHaar_eq_map_restriction F E bas γ hγ μTH μTG hμ
  have hνG' : IsCompatible D (Measure.map ρ (sphericalHaar F rH)) μTG (Measure.map eQ νH) := by
    subst μTG
    let : (Measure.map eC μTH).IsMulRightInvariant := isMulRightInvariant_map eC μTH
    simpa only [hAmbient] using isCompatible_map_equiv ι C D eC hCApply eQ (fun _ => rfl)
      (sphericalHaar E rH) μTH νH hνH
  have hClosed : IsClosed (D : Set (GeneralLinear ((rH + 1) * 1) F.Carrier)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id g
  let : LocallyCompactSpace D := hClosed.locallyCompactSpace
  let : SecondCountableTopology D := IsEmbedding.subtypeVal.secondCountableTopology
  let : μTG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μTG
  have hνEq : νG = Measure.map eQ νH := by
    simpa only [one_smul] using hνG.eq_smul_of_subgroup_smul hClosed hνG' (c := 1) (by simp)
  let ψ : GeneralLinear ((rH + 1) * 1) F.Carrier → ℂ := ⇑φ ∘ ρ.symm
  have hWeight : ∀ c ∈ D, (κ.comp GeneralLinear.determinant) c = 1 := fun c _ => hκ₁ _
  change inductionTransferFactor bas κ σ e₀ γ * kappaOrbitalIntegral κ g νG ψ = _
  rw [inductionTransferFactor, hFactor₁, hFactor₂, Complex.ofReal_one, one_mul, one_mul,
    kappaOrbitalIntegral, dite_eq_left hWeight, weightedOrbitalIntegral, hνEq]
  change (∫ q, weightedOrbitFunction (κ.comp GeneralLinear.determinant) g hWeight ψ q
      ∂Measure.map eQ.toMeasurableEquiv νH) = orbitalIntegral γ νH ⇑(b φ)
  rw [integral_map_equiv, orbitalIntegral, twistedOrbitalIntegral]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change ((κ (GeneralLinear.determinant (ι x)) : Circle) : ℂ) * ψ ((ι x)⁻¹ * g * ι x) =
      b φ (x⁻¹ * γ * x)
    have hConj : (ι x)⁻¹ * g * ι x = ι (x⁻¹ * γ * x) := by
      rw [← hig, map_mul, map_mul, map_inv]
    have hEval (y : GeneralLinear (rH + 1) E.Carrier) : b φ y = φ (η y) := by
      exact (congrArg (fun c : SphericalHeckeAlgebra E rH => c y)
        (congrArg (fun a => a φ) hbTransport)).trans
        (sphericalHeckeFieldPullback_apply E F e.symm rH φ y)
    calc
      _ = ψ (ι (x⁻¹ * γ * x)) := by rw [hκ₁, Circle.coe_one, one_mul, hConj]
      _ = φ (η (x⁻¹ * γ * x)) := congrArg (⇑φ) (ρ.symm_apply_apply _)
      _ = _ := (hEval _).symm

end Langlands.BaseChange
