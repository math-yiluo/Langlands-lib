import Langlands.Global.AdelicFullSourceBruhatSummandLowerContinuation
import Langlands.Global.AdelicProperEisensteinOrthogonalityStatement
import Langlands.Global.AdelicNormalizedWeakLeviSliceTop
import Langlands.Global.AdelicCharacteristicShellLeviSlice
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.Global.AdelicWeakShellTestFactors

/-! # Pointwise norm-one pairings of proper-target Bruhat fibres -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
open RestrictionSplitCentre (canonicalSubgroup)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p closedU

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M Q
local notation "B" => AdelicGroupPoints F M
local notation "QM" => NormOneRationalQuotient F M
local notation "dm" => normOneRationalQuotientHaarMeasure F M
local notation "low" => fam.intrinsicStandardFamily Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "KM" => K.comap (inc).toMonoidHom
local notation "KMinf" => (KM).comap (ofInfinite F M).toMonoidHom
local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "IdxL" => StandardIndex F M (low).i (low).ν
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

private local instance properFibreLeviAffineHom (J : Idx) : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance properFibreLeviAffine (J : Idx) : IsAffine (fam.M J).X.left := fam.affineM J
private local instance properFibreLeviFiniteType (J : Idx) : LocallyOfFiniteType (fam.M J).X.hom :=
  fam.finiteTypeM J
private local instance properFibreLowerLeviAffine (J : IdxL) : IsAffine ((low).M J).X.left := (low).affineM J
private local instance properFibreLowerLeviFiniteType (J : IdxL) : LocallyOfFiniteType ((low).M J).X.hom :=
  (low).finiteTypeM J
private local instance properFibreLowerMono : Mono (low).i.hom.hom.left :=
  (low).maximalSplit.isSplitSubtorus.mono
private local instance properFibreLowerWeyl : Fintype (relativeWeylGroup (low).i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)

/-- The restriction to `M_Q(𝔸)¹ k` pairs absolutely and to zero against every
split-centre-invariant square-integrable automorphic test of the Levi, for every
right compact translate `k`. -/
def HasNormOneLeviFibreOrthogonality (f : A → ℂ) : Prop :=
  ∀ (k : K) (ψ : B → ℂ),
    IsAutomorphicFunctionOn F M hsM hcM (rationalSubgroup F M) KMinf rhoM ψ →
    IsLeftInvariantUnder F M (canonicalSubgroup F M) ψ → MemLp (normOneRationalRestriction ψ) 2 dm →
    let prod (q : QM) := ψ (q.out : normOneSubgroup F M).val *
      starRingEnd ℂ (f (inc (q.out : normOneSubgroup F M).val * k.val))
    Integrable prod dm ∧ ∫ q, prod q ∂dm = 0

/-- A continued full-source Bruhat summand with proper target intersection has
orthogonal norm-one Levi fibres at every point of the imaginary parameter axis. -/
def ProperBruhatNormOneFibrePairingsStatement
    {source : Idx} (b : fam.StandardBruhatConstantTermData source Q)
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (hKP : IsIwasawaCompact (fam.p source) K)
  (r : ParabolicRootPresentation (fam.p source) (fam.l source) (fam.a source))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A source).toGrp) (hT : IsSplitTorus r.data.T.toGrp) : Prop :=
  EisensteinImaginaryContinuationStatement → ProperEisensteinNormOneOrthogonalityStatement →
  IntertwiningSquareIntegrableExpansionStatement →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
  IsIwasawaCompact ((low).p (low).bot) KM → IsClosedSubgroup rho →
  ∀ (φ : A → ℂ), IsSquareIntegrableInducedForm K hKP.isCompact rho hsmooth hcalc
    (fam.p source) (fam.iU source) (fam.l source) φ →
  ∀ (w : b.FullSourceIndex), b.targetIndex w.val < Q →
  ∀ (term : Param[source] → A → ℂ) (D : Set Param[source]),
    range (imaginaryParameter F (fam.P source)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → term lam = b.summand (fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)) w.val φ lam) →
  ∀ x : RealCharacterParameter F (fam.P source),
    fam.HasNormOneLeviFibreOrthogonality Q rho (K := K) (term (imaginaryParameter F (fam.P source) x))

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem properBruhatNormOneFibrePairings
    {source : Idx} (b : fam.StandardBruhatConstantTermData source Q)
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (hKP : IsIwasawaCompact (fam.p source) K)
  (r : ParabolicRootPresentation (fam.p source) (fam.l source) (fam.a source))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A source).toGrp) (hT : IsSplitTorus r.data.T.toGrp) :
    fam.ProperBruhatNormOneFibrePairingsStatement (source := source) Q rho hsmooth hcalc b hK hKP r hA hT := by
  classical
  let hMin := fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)
  intro hCont hOrth hExp hMax hMaxM hKM hrho φ hφ w hStrict term D hD hTerm hTermReg x
  let I := b.targetIndex w.val
  let hIQ : I ≤ Q := b.targetIndex_le w.val
  let L := fam.intrinsicStandardIndex Q I hIQ
  let hKL := (low).isIwasawaCompact_index hKM L
  let rL := (low).standardPresentation L
  let hAL := (low).isSplitTorus_splitComponent L
  let hTL := (low).isSplitTorus_torus
  let : Mono (CommGroupScheme.groupHom ((low).f L)).hom.hom.left := rL.mono_groupHom_f
  have hL : L ≠ (low).top := by
    intro h
    have he := h.trans (fam.intrinsicStandardIndex_self Q).symm
    have hval := congrArg (fun J : IdxL => J.val) he
    exact hStrict.ne (Subtype.ext hval)
  have hProper : SubgroupFunctor.range ((low).p L) ≠ ⊤ := by
    intro he
    apply hL
    apply le_antisymm ((low).le_top L)
    apply ((low).le_iff_range_le (low).top L).mpr
    calc
      _ ≤ (⊤ : SubgroupFunctor M) := fun _ => _root_.le_top
      _ = _ := he.symm
  obtain ⟨κ, hκ, v, coeff, c, Dv, _, _, _, hv, hDv, _, _, _, _, _, himag, hLast⟩ :=
    b.fullSourceBruhatSummandLowerContinuation w r hA hT hMin hKP (fam.isIwasawaCompact_index hK I)
      hKL rho hsmooth hcalc hExp hMax hMaxM hKM hrho φ hφ
  let : Fintype κ := hκ
  let e := Fintype.equivFin κ
  let g (i : Fin (Fintype.card κ)) := v (e.symm i)
  have hg (i : Fin (Fintype.card κ)) := hv (e.symm i)
  have hρM := fam.isClosedSubgroup_leviRestrict Q rho hrho
  obtain ⟨E, DE, hDE, hE, hReg⟩ := hCont F M ((low).P L) ((low).M L) ((low).U L) ((low).A L)
    ((low).p L) ((low).iU L) ((low).l L) ((low).a L) rL hAL hTL (low).connectedReductive
    ((low).isUnipotentRadical L) KM hKL rhoM hsM hcM hMaxM hρM (Fintype.card κ) g hg
  let lam := imaginaryParameter F (fam.P source) x
  obtain ⟨mu, hμ⟩ := himag x
  have hEval (k : K) (m : normOneSubgroup F M) :
      term lam (inc m.val * k.val) = ∑ a : κ, coeff a lam * c a k * E (e a)
        (imaginaryParameter F ((low).P L) mu) m.val := by
    have hZ := hLast term D (fun a z => E (e a) z) DE hTerm hTermReg
      (fun a m => hE (e a) m) (fun a => by simpa only [g, Equiv.symm_apply_apply] using hReg (e a))
      lam (hD (mem_range_self x)) (hDv (mem_range_self x)) (hDE ⟨mu, hμ⟩) (0 : fam.relativeSimpleRoots Q → ℝ) k m.val
    have hB : (fam.relativeSplitCoordinatesEquiv Q).symm (0 : fam.relativeSimpleRoots Q → ℝ) = 1 := by
      let E₀ := (fam.relativeCorootHaar Q).choose
      apply (fam.relativeSplitCoordinatesEquiv Q).injective
      rw [Homeomorph.apply_symm_apply]
      change 0 = (E₀ 1).toAdd
      rw [map_one]
      rfl
    have hLift : fam.liftedRelativeSplitPoint hIQ (0 : fam.relativeSimpleRoots Q → ℝ) = 1 := by
      apply Subtype.ext
      apply (isClosedEmbedding_map F (fam.P I) G (fam.p I)).injective
      rw [show map F (fam.P I) G (fam.p I) (fam.liftedRelativeSplitPoint hIQ 0).val =
        fam.relativeSplitAdelicPoint Q 0 from (fam.map_splitLift hIQ _).trans
          (fam.map_relativeParabolicSplitPoint Q _), fam.relativeSplitAdelicPoint_zero, Subgroup.coe_one, map_one]
    rw [fam.normalizedRelativeLeviSlice_of_mem_normOne Q _ _ _ m.property,
      fam.relativeSplitAdelicPoint_zero, hB, hLift, ← hμ] at hZ
    simpa [relativeParabolicSplitPoint, halfModulus, parameterPower, characterLog_one] using hZ
  intro k ψ hψ hCent hL₂
  let a (i : κ) := coeff i lam * c i k
  let vE (i : κ) (q : QM) := E (e i) (imaginaryParameter F ((low).P L) mu) (q.out : normOneSubgroup F M).val
  let t (q : QM) := ψ (q.out : normOneSubgroup F M).val
  have hEach (i : κ) : Integrable (fun q => vE i q * starRingEnd ℂ (t q)) dm ∧
      ∫ q, vE i q * starRingEnd ℂ (t q) ∂dm = 0 := by
    have h := hOrth F M ((low).P L) ((low).M L) ((low).U L) ((low).A L)
      ((low).p L) ((low).iU L) ((low).l L) ((low).a L) rL hAL hTL (low).connectedReductive
      ((low).isUnipotentRadical L) hProper KM hKL rhoM hsM hcM hMaxM hρM (g (e i)) (hg (e i))
      (E (e i)) DE hDE (hE (e i)) (hReg (e i)) ψ hψ hCent hL₂ mu 1
    have hProd : normOneCuspidalPairingIntegrand (E (e i) (imaginaryParameter F ((low).P L) mu))
        ψ (1 : B) = (fun q => vE i q * starRingEnd ℂ (t q)) := by
      funext q
      simp only [normOneCuspidalPairingIntegrand, vE, t, mul_one]
    change Integrable (normOneCuspidalPairingIntegrand _ _ (1 : B)) dm ∧
      (∫ q, normOneCuspidalPairingIntegrand _ _ (1 : B) q ∂dm) = 0 at h
    rw [hProd] at h
    exact h
  let U (q : QM) := ∑ i, a i * (vE i q * starRingEnd ℂ (t q))
  have hInt : Integrable U dm := integrable_finsetSum _ fun i _ => (hEach i).1.const_mul _
  have hZero : ∫ q, U q ∂dm = 0 := by
    rw [show U = (fun q => ∑ i, a i * (vE i q * starRingEnd ℂ (t q))) from rfl,
      integral_finsetSum _ fun i _ => (hEach i).1.const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hEach i).2, mul_zero]
  have hf : (fun q : QM => ψ (q.out : normOneSubgroup F M).val *
      starRingEnd ℂ (term lam (inc (q.out : normOneSubgroup F M).val * k.val))) =
      fun q => starRingEnd ℂ (U q) := by
    funext q
    have he : U q = (∑ i, a i * vE i q) * starRingEnd ℂ (t q) := by
      simp only [U, Finset.sum_mul, mul_assoc]
    rw [he, map_mul, hEval k q.out]
    simp only [a, vE, t, Complex.conj_conj, mul_comm (ψ _)]
  change Integrable _ dm ∧ (∫ q, _ ∂dm) = 0
  rw [hf]
  refine ⟨Complex.conjCLE.integrable_comp_iff.mpr hInt, ?_⟩
  rw [integral_conj, hZero, map_zero]

end Langlands.Global.StandardParabolicFamily
