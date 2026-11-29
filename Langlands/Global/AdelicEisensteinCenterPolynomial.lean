import Langlands.Algebra.EnvelopingCenterShiftCharpoly
import Langlands.Global.AdelicParameterCharacterDifferential
import Langlands.Global.AdelicEisensteinRegularAutomorphyReduction
import Langlands.Global.AdelicEisensteinDifferentialContinuation
import Langlands.Global.AdelicEisensteinRegularRegion

/-! # Polynomial relations for fixed central operators on continued Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Set
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Algebra.EnvelopingCharacterShift

private theorem differentiable_aeval_of_linear {σ : Type*} {m : ℕ}
    (q : MvPolynomial σ ℂ) (x : σ → (Fin m → ℂ) →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun s => MvPolynomial.aeval (fun j => x j s) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
      using (differentiable_const a : Differentiable ℂ fun _ : Fin m → ℂ => a)
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P j hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hP.mul (x j).toContinuousLinearMap.differentiable

/-- For every fixed central operator, a finite spectral polynomial relation on the
continued Eisenstein series is supplied by the shifted finite Levi quotient.
The constant coefficient is nonzero at parameters where the shifted image is the identity. -/
def EisensteinCenterPolynomialStatement : Prop :=
  ParabolicLeviCenterRestrictionStatement.{0} → EisensteinMeromorphicContinuationStatement.{0} →
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν)
    [IsClosedImmersion (fam.p P).hom.hom.left]
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p P) K),
    IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
    IsAutomorphicFunctionOn F G hsmooth hcalc
      (parabolicQuotientSubgroup F (fam.p P) (fam.iU P) (fam.l P))
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∀ (E : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P P))),
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F (fam.M P) (fam.leviSmooth P)
    let := smoothLieGroup F (fam.M P) (fam.leviSmooth P)
    let : LieGroup 𝓘(ℝ, smoothModel F (fam.leviDim P)) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F (fam.M P)) := LieGroup.of_le (n := ∞) (by simp)
    let ZG := AdelicEnvelopingCenter F G hsmooth
    let ZM := AdelicEnvelopingCenter F (fam.M P) (fam.leviSmooth P)
    let LM := AdelicComplexLieAlgebra F (fam.M P) (fam.leviSmooth P)
    let differential := fun lam : ComplexCharacterParameter F (fam.P P) =>
      plotSmoothCharacterDifferential F (fam.M P) (fam.leviSmooth P)
        (leviParameterCharacter F (fam.l P) lam)
    ∃ (transfer : ZG →ₐ[ℂ] ZM) (J : Ideal ZM), transfer.Finite ∧ Module.Finite ℂ (ZM ⧸ J) ∧
      ∃ hbr : ∀ lam, ∀ X Y : LM, differential lam ⁅X, Y⁆ = 0,
        ∀ (z : ZG) {m : ℕ} (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P P)),
          ∃ (k : ℕ) (c : ℕ → (Fin m → ℂ) → ℂ), 0 < k ∧
            (∀ i, Differentiable ℂ (c i)) ∧
            (∀ s, Ideal.Quotient.mk J (centerShift (differential (e s)) (hbr (e s)) (transfer z)) = 1 →
              c 0 s ≠ 0) ∧
            ∀ s, e s ∈ D →
              ∃ f : FinitePlotSmoothRationalFunctions F G, evaluate F G f.val = E (e s) ∧
                ∑ i ∈ Finset.range k, c i s •
                  adelicEnvelopingAction F G hsmooth hcalc (z.val ^ i) f = 0

set_option maxHeartbeats 1500000 in
theorem eisensteinCenterPolynomial : EisensteinCenterPolynomialStatement := by
  classical
  intro hCenter hMero F _ _ G _ _ _ fam P _ r _ _ _ hA hT K hK hKmax N d rho hN hrho
    hsmooth hcalc φ hφ E D hE hreg _ _ _ _ ZG ZM LM differential
  have hleft : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p P) (fam.iU P)) φ :=
    fun u hu x => hφ.1 u (Subgroup.mem_sup_left hu) x
  obtain ⟨transfer, J, htransfer, hJ, hkill⟩ := parameterTwistCenterFamily hCenter F G fam P K hK hKmax
    hsmooth hcalc φ hleft hφ.2.1 hφ.2.2.2.1
  let : Module.Finite ℂ (ZM ⧸ J) :=
    (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ J)).mp hJ
  choose hbr hann using hkill
  obtain ⟨δ, hδ⟩ := adelicParameterCharacterDifferential F (fam.M P) (fam.P P)
    (fam.isCompatible P).levi.isConnectedReductive (fam.leviSmooth P) (fam.l P)
  have hδ' (lam : ComplexCharacterParameter F (fam.P P)) : δ lam = differential lam := hδ lam
  refine ⟨transfer, J, htransfer, inferInstance, hbr, fun z m e => ?_⟩
  let π : ZM →ₐ[ℂ] ZM ⧸ J := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨q, -, hq⟩ := envelopingCenterShiftCharpoly π (transfer z)
  let Q (s : Fin m → ℂ) := q.map (MvPolynomial.aeval (fun X : LM => differential (e s) X)).toRingHom
  let k := q.natDegree + 1
  let c (i : ℕ) (s : Fin m → ℂ) := (Q s).coeff i
  let forms (X : LM) : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) X).comp (δ.comp e.toLinearMap)
  have hc (i : ℕ) : Differentiable ℂ (c i) := by
    have heq : c i = fun s => MvPolynomial.aeval (fun X => forms X s) (q.coeff i) := by
      funext s
      simp only [c, Q, Polynomial.coeff_map]
      change MvPolynomial.aeval (fun X : LM => differential (e s) X) (q.coeff i) =
        MvPolynomial.aeval (fun X : LM => δ (e s) X) (q.coeff i)
      rw [hδ']
    rw [heq]
    exact differentiable_aeval_of_linear (q.coeff i) forms
  refine ⟨k, c, Nat.succ_pos _, hc, fun s => (hq (differential (e s)) (hbr (e s))).2, ?_⟩
  have hG := fam.connectedReductive
  have hUR := fam.isUnipotentRadical P
  obtain ⟨R, hR⟩ := hreg
  obtain ⟨R₀, hR₀⟩ := exists_regular_eisensteinSeries_slices F G (fam.P P) (fam.M P) (fam.U P)
    (fam.A P) (fam.p P) (fam.iU P) (fam.l P) (fam.a P) r hA hT hG hUR K hK
    rho hN hrho hsmooth hcalc φ hKmax hφ
  let W := {s | r.IsRegularParameter hA hT (max R R₀) (e s)}
  refine eisensteinDifferentialContinuation hMero r hA hT hK hG hUR rho hN hrho
    hsmooth hcalc hKmax hφ hE ⟨R, hR⟩ e k (fun i => z.val ^ i) c hc
    (W := W) (r.isOpen_regularParameter_inCoordinates hA hT _ e)
    (r.nonempty_regularParameter_inCoordinates hA hT _ e) ?_
  intro s hs f hf
  let lam := e s
  let θ := centerShift (differential lam) (hbr lam)
  let w := Polynomial.aeval z (Q s)
  have hmem : θ (transfer w) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (π.comp (θ.comp transfer)) (Polynomial.aeval z (Q s)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact (hq (differential lam) (hbr lam)).1
  have hfSum := hf.trans (hR lam (isRegularParameter_mono r hA hT (le_max_left _ _) hs))
  obtain ⟨hsm, -, -, hAnn⟩ := hR₀ lam
    (isRegularParameter_mono r hA hT (le_max_right _ _) hs)
  have hzero : adelicEnvelopingAction F G hsmooth hcalc w.val f = 0 := by
    apply finitePlotSmoothSlice_injective F G
    funext b
    change finitePlotSmoothSlice F G b (finitePlotSmoothEnvelopingAction F G hsmooth hcalc w.val f) =
      finitePlotSmoothSlice F G b 0
    rw [finitePlotSmoothSlice_envelopingAction, map_zero]
    have hslice : (finitePlotSmoothSlice F G b f).val =
        functionInfiniteSlice F G (hK.eisensteinSeries φ lam) b := by
      funext x
      rw [finitePlotSmoothSlice_apply, hfSum]
      rfl
    rw [show finitePlotSmoothSlice F G b f =
      ⟨_, hsm.2.1 b⟩ from Subtype.ext hslice]
    exact hAnn w.val (fun b hb => hann lam w hmem b hb) b (hsm.2.1 b)
  have hdeg : (Q s).natDegree < k := Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _)
  have hw : w.val = ∑ i ∈ Finset.range k, c i s • z.val ^ i := by
    change (Subalgebra.val ZG) (Polynomial.aeval z (Q s)) = _
    rw [← Polynomial.aeval_algHom_apply, (Q s).as_sum_range_C_mul_X_pow' hdeg]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def, c, Subalgebra.val_apply]
  rw [hw, map_sum] at hzero
  simpa only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using hzero

end Langlands.Global
