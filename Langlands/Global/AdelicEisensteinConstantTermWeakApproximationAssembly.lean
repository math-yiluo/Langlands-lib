import Langlands.Global.AdelicStandardConstantTermConeApproximation
import Langlands.Global.AdelicConstantTermCompactChangeContinuation
import Langlands.Global.AdelicConstantTermConeCompactChange
import Langlands.Global.AdelicEisensteinFixedCompactStandardization
import Langlands.Global.AdelicEisensteinFamilyCompacts
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction

/-! # Assembly of the Eisenstein constant-term cone approximation -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic AdelicSiegelFactors Langlands.Group.RelativeWeylIndexing
  Langlands.Aubert.General.RationalPointFamily WavePacketCompactChange

section StandardPair

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKI : IsIwasawaCompact (fam.p I) K)
  (hKJ : IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

private local instance : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
private local instance : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left :=
  (fam.rootPresentation I).mono_groupHom_f

set_option maxHeartbeats 3500000 in
/-- For a standard pair, change from the given maximal compact to one with
all standard Levi intersections maximal, then restore the original height. -/
theorem StandardParabolicFamily.standardConstantTermConeApproximation_of_maximalCompact :
    IntertwiningSquareIntegrableExpansionStatement → EisensteinImaginaryContinuationStatement →
    EisensteinUniformTemperednessStatement → EisensteinJointRootHyperplaneStatement.{0} →
    AdelicAutomorphicExponentDecompositionStatement → SquareIntegrableConstantTermExponentSignsStatement →
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (φ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ (E : ComplexCharacterParameter F (fam.P I) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P I))),
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R, ∀ lam, (fam.rootPresentation I).IsRegularParameter (fam.isCompatible I).splitComponent.1.1.1
        fam.maximalSplit.isSplitSubtorus.1 R lam → E lam = hKI.eisensteinSeries φ lam) →
      ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P I))
        (C : Set (Fin n → ℝ)), IsCompact C →
        ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
          IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
          (∃ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ J.val) →
          ∀ (δ : ℝ), 0 < δ → ∀ (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints F G)), IsCompact Ω →
            HasConstantTermConeApproximation (i := fam.i) (ν := fam.ν) hKJ j rho C J.val δ t Ω
              (fun x => fam.constantTerm J (E (imaginaryParameter F (fam.P I) (e x)))) := by
  classical
  intro hExpansion hCont hTemp hJoint hDec hSign hKmax hrho φ hφ E D hD hE hreg
    n e C hC T₀ j hsetup hproper δ hδ t Ω hΩ
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let : IsClosedImmersion (fam.iU J ≫ fam.p J).hom.hom.left := fam.closedU J
  obtain ⟨L, hLmax, hL0, hLLevi⟩ := fam.exists_goodCompact Langlands.Geometry.Building.bruhatTitsAvailability
  let hLI := fam.isIwasawaCompact_of_minimal hL0 I
  let hLJ := fam.isIwasawaCompact_of_minimal hL0 J
  have hmin : fam.indexOfSimpleRoots ∅ = fam.bot := Subtype.ext (rootSet_empty fam.i fam.ν)
  have hLmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) L := hmin.symm ▸ hL0
  obtain ⟨b, hb⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G
    (K.comap (ofInfinite F G).toMonoidHom) (L.comap (ofInfinite F G).toMonoidHom) fam.connectedReductive
    hKmax.isMaximalCompact_comap_ofInfinite hLmax.isMaximalCompact_comap_ofInfinite
  have hb' : (L.comap (ofInfinite F G).toMonoidHom).map (MulAut.conj b⁻¹).toMonoidHom =
      K.comap (ofInfinite F G).toMonoidHom := by
    have hcomp : (MulAut.conj b⁻¹).toMonoidHom.comp (MulAut.conj b).toMonoidHom = MonoidHom.id _ := by
      ext y
      simp [mul_assoc]
    rw [← hb, Subgroup.map_map, hcomp, Subgroup.map_id]
  obtain ⟨q, v, EL, DL, weight, hv, hEL, hweight, hnorm, hsum⟩ :=
    fam.constantTermCompactChangeContinuation J hKI hLI rho hsmooth
      hCont hJoint hrho hKmax hLmax b hb φ hφ E D hD hE hreg e
  obtain ⟨r, u, hu, hcover, -⟩ :=
    exists_cutoff_family (iU := fam.iU J) (l := fam.l J) hLJ hKJ b⁻¹ hLmax hKmax hb' rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
  let s := ofInfinite F G b⁻¹
  let Ω' := (fun g => g * s) '' Ω
  have hΩ' : IsCompact Ω' := hΩ.image (continuous_id.mul continuous_const)
  let f (i : Fin q) (x : Fin n → ℝ) := fam.constantTerm J (EL i (imaginaryParameter F (fam.P I) (e x)))
  have hL (i : Fin q) : HasConstantTermConeApproximation (i := fam.i) (ν := fam.ν)
      hLJ j rho C J.val δ t Ω' (f i) :=
    fam.standardConstantTermConeApproximation hLI hLmin hLJ rho hsmooth
      hExpansion hCont hTemp hJoint hDec hSign hLmax hLLevi hrho (v i) (hv i) (EL i) DL hEL.1
      (hEL.2.1 i) (hEL.2.2 i) e C hC T₀ j hsetup hproper δ hδ t Ω' hΩ'
  have hK (i : Fin q) := HasConstantTermConeApproximation.rightTranslate hLJ hKJ j rho C J.val δ t Ω
    hrho u hu hcover (f i) (hL i)
  have hΔ : Set.Nonempty (simpleRelativeRoots fam.i fam.ν) := by
    obtain ⟨α, hα, -⟩ := hproper
    exact ⟨α, hα⟩
  have hfit : (fun x => fam.constantTerm J (E (imaginaryParameter F (fam.P I) (e x)))) =
      fun x g => ∑ i, weight i x * f i x (g * s) := by
    funext x g
    have h := hsum x (g * s)
    have hs : s * ofInfinite F G b = 1 := by
      change ofInfinite F G b⁻¹ * ofInfinite F G b = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    rwa [mul_assoc, hs, mul_one] at h
  rw [hfit]
  exact HasConstantTermConeApproximation.sum hKJ j rho C J.val δ t Ω hΔ
    (fun i x g => f i x (g * s)) weight hweight (fun i x _ => (hnorm i x).le) hK

end StandardPair

set_option maxHeartbeats 1800000 in
/-- The analytic inputs to the constant-term cone estimate imply the
approximation for all data of the target statement: every parabolic presentation, every
maximal compact subgroup that is Iwasawa for the inducing parabolic, for the minimal standard
parabolic of the Siegel setup and for the target parabolic, and every Siegel setup. The third
input is the uniform Siegel bound on the values of the Eisenstein series (the case `u = 1` of
the estimate in Delorme's Proposition 4.1). -/
def EisensteinConstantTermWeakApproximationAssemblyStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → EisensteinImaginaryContinuationStatement →
  EisensteinUniformTemperednessStatement → EisensteinJointRootHyperplaneStatement.{0} →
  EisensteinConstantTermWeakApproximationStatement

set_option maxHeartbeats 4800000 in
theorem eisensteinConstantTermWeakApproximationAssembly :
    EisensteinConstantTermWeakApproximationAssemblyStatement := by
  classical
  intro hExpansion hCont hTemp hJoint
    F _ _ G P M U A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU K hK N d rho hsmooth
    hcalc φ hKmax hrho hφ E D hD hmero hreg n e C hC T i ν T₀ j hset hK0 J hJ hJne hKQ δ hδ t Ω hΩ
  have hDec := adelicNormalizedExponentDecompositionReduction
    (parabolicHarishChandraFiniteness_of_arithmetic_and_center
      (arithmeticHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction)
      parabolicLeviCenterRestriction)
  have hSign := squareIntegrableConstantTermExponentSigns
  let : IsClosedImmersion (Standard.unipotentHom i ν J).hom.hom.left :=
    Standard.isClosedSubgroup_unipotentHom i ν J
  let : IsAffineHom (Standard.unipotentScheme i ν J).X.hom :=
    (Standard.isClosedSubgroup_unipotentHom i ν J).isAffineHom
  let : IsAffine (Standard.unipotentScheme i ν J).X.left :=
    isAffine_of_isAffineHom (Standard.unipotentScheme i ν J).X.hom
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hset.1 ν hset.2.1
  let J' : StandardIndex F G fam.i fam.ν := ⟨J, hJ⟩
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup _ fam.maximalSplit)
  have hKbot : IsIwasawaCompact (fam.p fam.bot) K := hK0
  have hKJ : IsIwasawaCompact (fam.p J') K := hKQ
  obtain ⟨I, hKI, eC, eR, φ', E', D', phase, hφ', hre, hD', hE', hphase, hnorm, hEeq, hreg'⟩ :=
    eisensteinFixedCompactStandardization p iU l a r hA hT fam hK rho hsmooth hcalc
      hU hKbot φ hφ E D hD hmero hreg
  let : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := (fam.rootPresentation I).mono_groupHom_f
  have happ : HasConstantTermConeApproximation (i := fam.i) (ν := fam.ν) hKJ j rho C J'.val δ t Ω
      (fun x => fam.constantTerm J' (E' (imaginaryParameter F (fam.P I) ((e.trans eR) x)))) :=
    fam.standardConstantTermConeApproximation_of_maximalCompact hKI hKJ rho hsmooth
      hExpansion hCont hTemp hJoint hDec hSign hKmax hrho φ' hφ' E' D' hD' hE' hreg'
      (e.trans eR) C hC T₀ j hset hJne δ hδ t Ω hΩ
  have hΔ : Set.Nonempty (simpleRelativeRoots i ν) := by
    obtain ⟨α, hα, -⟩ := hJne
    exact ⟨α, hα⟩
  let f (x : Fin n → ℝ) := fam.constantTerm J' (E' (imaginaryParameter F (fam.P I) ((e.trans eR) x)))
  let c (x : Fin n → ℝ) := phase (imaginaryParameter F P (e x))
  have hUeq : fam.iU J' ≫ fam.p J' = Standard.unipotentHom i ν J :=
    Standard.unipotentToParabolic_comp i ν J
  let : IsClosedImmersion (fam.iU J' ≫ fam.p J').hom.hom.left := fam.closedU J'
  change HasConstantTermConeApproximation (i := i) (ν := ν) hKQ j rho C J δ t Ω
    (fun x => subgroupConstantTerm F (Standard.unipotentHom i ν J) (E (imaginaryParameter F P (e x))))
  have heq : (fun x => subgroupConstantTerm F (Standard.unipotentHom i ν J)
      (E (imaginaryParameter F P (e x)))) = fun x g => c x * f x g := by
    funext x g
    rw [hEeq, hre, subgroupConstantTerm_smul]
    exact congrArg (c x * ·) (subgroupConstantTerm_eq_of_range_eq (Standard.unipotentHom i ν J)
      (fam.iU J' ≫ fam.p J') (congrArg SubgroupFunctor.range hUeq.symm)
      (E' (imaginaryParameter F (fam.P I) (eR (e x)))) g)
  rw [heq]
  have hsum := HasConstantTermConeApproximation.sum hKQ j rho C J δ t Ω hΔ
    (fun _ : Unit => f) (fun _ => c) (fun _ => hphase n e)
    (fun _ x _ => (hnorm (e x)).le) (fun _ => happ)
  simpa using hsum

end Langlands.Global
