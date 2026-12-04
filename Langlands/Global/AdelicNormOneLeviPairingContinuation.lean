import Langlands.Global.AdelicRelativeGammaShellTwist
import Langlands.Global.AdelicRelativeGammaCompactKernel
import Langlands.Global.AdelicIntegratedRelativeGammaContinuation

/-! # The constant coefficient of a compact-averaged lower Levi term -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative Langlands.Analysis Langlands.Analysis.Meromorphic
  Langlands.Analysis.ConeIntegral

private theorem integral_prod_fibre_eq {A B C E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
    (da : Measure A) (db : Measure B) (dc : Measure C) (de : Measure E)
    [SFinite da] [SFinite db] [SFinite dc] [SFinite de]
    {f g : (A × (B × C)) × E → ℂ}
    (hf : Integrable f ((da.prod (db.prod dc)).prod de))
    (hg : Integrable g ((da.prod (db.prod dc)).prod de))
    (heq : ∀ a c e, (∫ b, f ((a, b, c), e) ∂db) = ∫ b, g ((a, b, c), e) ∂db) :
    (∫ z, f z ∂((da.prod (db.prod dc)).prod de)) = ∫ z, g z ∂((da.prod (db.prod dc)).prod de) := by
  rw [integral_prod_symm _ hf, integral_prod_symm _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with e hfe hge
  rw [integral_prod _ hfe, integral_prod _ hge]
  refine integral_congr_ae ?_
  filter_upwards [hfe.prod_right_ae, hge.prod_right_ae] with a hfa hga
  rw [integral_prod_symm _ hfa, integral_prod_symm _ hga]
  exact integral_congr_ae (ae_of_all _ fun c => heq a c e)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "pr[" R "]" => levelProjection hG hi ν D (R : Set Roots)
local notation "dk" => compactHaarProbability F G K hK.isCompact

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "low[" P "]" => (Fam).intrinsicStandardFamily Q[P]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "FM[" P "," R "," h "]" => (low[P]).M L[P,R,h]
local notation "pM[" P "," R "," h "]" => (low[P]).p L[P,R,h]
local notation "MK[" P "]" => (Fam).projectedLeviCompact Q[P] K
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "Γ[" P "," R "," h "]" => parabolicRationalNormOneSubgroup pM[P,R,h]
local notation "μR[" P "," R "," h "]" => LeftCosetSpace.haarQuotientMeasure Γ[P,R,h]
  (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,h])
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "X[" P "," R "]" => (P \ R : Finset Roots) → ℝ
local notation "Y[" P "," R "," h "]" => normOneSubgroup F FM[P,R,h] × MK[P]
local notation "Uω" => V T →ₗ[ℝ] ℂ
local notation "Param[" R "]" => ComplexCharacterParameter F ((Fam).P Q[R])

/-- The absolute-convergence condition for the split cone profiles. -/
def RelativeGammaShellConvergence {R P : Finset Roots} (hRP : R ⊆ P) (hPs : (P : Set Roots) ⊆ Δ)
    {k k' : ℕ} (lam : Fin k → Param[R]) (lam' : Fin k' → Param[R]) (ω : Uω) : Prop :=
  ∀ (jj : Fin k × Fin k') (α : (P \ R : Finset Roots)),
    0 < ((relativeGammaPairExponent hG hi hν R (lam jj.1) (lam' jj.2) + ω)
      (splitCoordinateVector hG hi ν D R P hPs
        (coneEquiv (mixed_bijective hG hi D hν hRP hPs) Finset.univ (bvec α)))).re

set_option maxHeartbeats 6700000 in
/-- For each lower parabolic, the compact-averaged fixed-displacement
integral has constant coefficient equal to the continuation at zero of
the compact-averaged twisted norm-one quotient integral. The remaining
exponents lie in the proper mixed cones. -/
theorem exists_relativeGammaShellContinuation {R P : Finset Roots}
    (hKmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (hle : Q[R] ≤ Q[P]) (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) :
    ∃ c₀ : ℝ, ∀ {φ ψ : Points → ℂ},
      (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ → (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ →
      ∀ (Tp : V T), (∀ α ∈ Δ, c₀ < eval T α Tp) →
      ∀ {k k' n : ℕ} (lam : Fin k → Param[R]) (lam' : Fin k' → Param[R])
        (f : Fin k → Points → ℂ) (f' : Fin k' → Points → ℂ),
      (∀ j, (Fam).HasPolynomialOrbit Q[R] (lam j) n (f j)) →
      (∀ j, (Fam).HasPolynomialOrbit Q[R] (lam' j) n (f' j)) →
      (Fam).constantTerm Q[R] φ = ∑ j, f j → (Fam).constantTerm Q[R] ψ = ∑ j, f' j →
      HasRegularRelativePairLabels hG hi hν D (SQ := P) lam lam' →
      let hPs : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
      let Γker (X : V T) (g : K) (m : normOneSubgroup F (M[P])) :=
        relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P Tp φ ψ g 1 X m
      let τker (ω : Uω) (g : K) (m : normOneSubgroup F (M[P])) :=
        leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m.val) g.val
      (∀ (X : V T) (g : K), Integrable (fun q : LeftCosetSpace Γ[P,R,hle] => Γker X g q.out) μR[P,R,hle]) →
      ∃ (C : Uω → ℂ) (U : Set Uω), IsMeromorphicInCoordinatesOn C U ∧ 0 ∈ U ∧
        (∀ ω, RelativeGammaShellConvergence hG hi hν D hRP hPs lam lam' ω →
          Integrable (fun z : K × LeftCosetSpace Γ[P,R,hle] => τker ω z.1 z.2.out) ((dk).prod μR[P,R,hle]) →
          (∫ z : K × LeftCosetSpace Γ[P,R,hle], τker ω z.1 z.2.out ∂((dk).prod μR[P,R,hle])) = C ω) ∧
        ∃ d : ℕ, IsPolyExpWithin (properRelativeGammaExponents hG hi hν D (SQ := P) lam lam') d
          (fun X => (∫ z : K × LeftCosetSpace Γ[P,R,hle], Γker X z.1 z.2.out ∂((dk).prod μR[P,R,hle])) - C 0) := by
  obtain ⟨c₀, hproj⟩ := exists_relativeGammaShellTwistFibre_eq hG hi hν D hK hρ hKmax rho hsmooth hrho hle hP hRP
  refine ⟨c₀, fun {φ ψ} hφ hψ Tp hTp {k k' n} lam lam' f f' hf hf' hdec hdec' hedge => ?_⟩
  intro hPs Γker τker hint
  let Ω := K × Y[P,R,hle]
  let dm := relativeGammaShellLeviMeasure hG hi hν hle
  let dk' := relativeGammaShellCompactMeasure hG hi hν hK P
  let dy : Measure Ω := (dk).prod (relativeGammaShellBaseMeasure hG hi hν hK hle)
  let : SigmaCompactSpace (normOneSubgroup F FM[P,R,hle]) :=
    (isClosed_normOneSubgroup F FM[P,R,hle]).sigmaCompactSpace
  let : SFinite dm := by
    unfold dm relativeGammaShellLeviMeasure
    infer_instance
  let : IsProbabilityMeasure dk' := compactHaarProbability_isProbabilityMeasure F (M[P]) MK[P] _
  let : SFinite dy := inferInstanceAs (SFinite ((dk).prod (dm.prod dk')))
  let := relativeLeviHaarQuotient_sFinite hG hi hν R P hle
  let v := splitCoordinateVector hG hi ν D R P hPs
  let ρ (jj : Fin k × Fin k') := relativeGammaPairExponent hG hi hν R (lam jj.1) (lam' jj.2)
  let p (z : Ω) (x : X[P,R]) := relativeGammaSplitProfile hG hi hν D hK hρ hP hle Tp φ ψ
    (relativeGammaShellBasePoint hG hi hν hle z.1 z.2) x
  let cutoff (X : V T) (x : X[P,R]) := (gammaPrime hG hi ν D R P (v x - Tp) X : ℂ)
  let τ (ω : Uω) (x : X[P,R]) := Complex.exp (ω (v x)) *
    (tau hG hi ν D (R : Set Roots) (P : Set Roots) (v x - Tp) : ℂ)
  have hvτ (ω : Uω) (x : X[P,R]) : relativeGammaShellTwist hG hi D hPs Tp ω x = τ ω x := by
    have hvR := splitCoordinateVector_mem_rootAnnihilator hG hi D hν hRP hPs x
    have hvP := splitCoordinateVector_mem_span hG hi D hRP hPs x
    change Complex.exp (ω (pr[R] (v x) - pr[P] (v x))) * _ = _
    rw [levelProjection_eq_self hG hi D hν ((Finset.coe_subset.mpr hRP).trans hPs) hvR,
      levelProjection_eq_zero_of_mem_corootSubspace hG hi hν D hPs hvP, sub_zero]
  have hpol (z : Ω) : p z ∈ polyExpSpace (fun jj => (ρ jj).comp v) (n + n) :=
    relativeGammaSplitProfile_mem_polyExpSpace hG hi hν D hK hρ hP hRP hle hPs Tp
      hφ.2.1.1 hφ.1 hf hf' hdec hdec' _
  have hρ₀ (jj : Fin k × Fin k') (α : (P \ R : Finset Roots)) :
      ρ jj (v (coneEquiv (mixed_bijective hG hi D hν hRP hPs) Finset.univ (bvec α))) ≠ 0 :=
    relativeGammaPairExponent_ne_zero_on_allRoot hG hi hν D hRP hPs hedge jj α
  obtain ⟨c, _, hchart⟩ := relativeGammaShellIntegration hG hi hν hK hle hP dk
  have hΓ (X : V T) : Integrable (fun z : Ω × X[P,R] => p z.1 z.2 * cutoff X z.2) (dy.prod volume) ∧
      (∫ z : K × LeftCosetSpace Γ[P,R,hle], Γker X z.1 z.2.out ∂((dk).prod μR[P,R,hle])) =
        (c : ℂ) * ∫ z : Ω × X[P,R], p z.1 z.2 * cutoff X z.2 ∂(dy.prod volume) := by
    have hΓj := integrable_relativeLeviGammaKernel_compact hG hi hν D hK hρ hKmax hle hP hRP Tp X
      rho hsmooth hφ hψ (hint X)
    have hΓinv (g : K) := (relativeLeviGammaTranslateKernel_measurable_invariant hG hi hν D hK hρ
      hle hP hRP Tp hφ.2.1.1 hφ.1 hψ.2.1.1 hψ.1 g 1 X).2
    obtain ⟨hI, hE⟩ := hchart (Γker X) hΓinv hΓj
    have hEq : ∀ z : Ω × X[P,R], relativeGammaShellKernelProfile hG hi hν hK hP hle
        (Γker X z.1.1) (z.1.2, z.2) = p z.1 z.2 * cutoff X z.2 :=
      fun z => relativeGammaShellKernelProfile_one hG hi hν D hK hρ hle hP hRP Tp X
        hφ.2.1.1 hφ.1 hψ.2.1.1 hψ.1 z.1.1 (z.1.2, z.2)
    refine ⟨hI.congr (ae_of_all _ hEq), hE.trans ?_⟩
    exact congrArg (((c : ℂ) * ·)) (integral_congr_ae (ae_of_all _ hEq))
  obtain ⟨C, U, hCU, hU, hτ, b, hcoef⟩ := integratedRelativeGammaContinuation hG hi D hν hRP hPs
    (Fin k × Fin k') ρ hρ₀ (-Tp) (n + n) Ω dy p hpol
    (by simpa only [sub_eq_add_neg, cutoff] using fun X => (hΓ X).1)
  let C' (ω : Uω) := (c : ℂ) * C ω
  have hC'U : IsMeromorphicInCoordinatesOn C' U := by
    simpa only [C', mul_comm (c : ℂ)] using hCU.mul_const' hCU.isOpenDenseInCoordinates (c : ℂ)
  refine ⟨C', U, hC'U, hU, ?_, ?_⟩
  · intro ω hω hτI
    have hτ' := hτ ω hω
    change Integrable (fun z : Ω × X[P,R] => p z.1 z.2 * τ ω z.2) (dy.prod volume) ∧ _ at hτ'
    have hτinv (g : K) (r : Γ[P,R,hle]) (m : normOneSubgroup F (M[P])) :
        τker ω g (r.val * m) = τker ω g m := by
      have hr := (Fam).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle r.property
      rw [rationalImage_familyParabolic hG hi hν (hRP.trans hP)] at hr
      simp only [τker, Subgroup.coe_mul, map_mul]
      exact leviPairingKernel_rational_mul hG hi hν D hK hρ hRP hP Tp ω
        (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hφ.1).1
        (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hψ.1).1 hr _ _
    obtain ⟨hI, hE⟩ := hchart (τker ω) hτinv hτI
    have hF := integral_prod_fibre_eq dk dm dk' (volume : Measure X[P,R]) hI hτ'.1
      (fun a b x => by
        simpa only [τker, p, hvτ] using hproj hφ hψ Tp hTp ω a b x)
    have hτEq : (∫ y : Ω, ∫ x, p y x * τ ω x ∂volume ∂dy) = C ω := by
      simpa only [τ, v, sub_eq_add_neg] using hτ'.2
    exact hE.trans (congrArg (fun u : ℂ => (c : ℂ) * u)
      (hF.trans ((integral_prod _ hτ'.1).trans hτEq)))
  · have hmono := hcoef.mono_exponents (B := properRelativeGammaExponents hG hi hν D (SQ := P) lam lam') (by
      rintro ℓ ⟨jj, S, hS, rfl⟩
      refine ⟨(R ∪ S.image Subtype.val : Finset Roots), ?_, properRelativeGamma_union_image hRP hS,
        jj.1, jj.2, ?_⟩
      · exact fun _ h => Finset.mem_union.mpr (Or.inl h)
      · rfl)
    refine ⟨b, (hmono.const_mul (c : ℂ)).congr fun X => ?_⟩
    rw [(hΓ X).2, integral_prod _ (hΓ X).1]
    simp only [C', cutoff, v, sub_eq_add_neg, mul_add, mul_neg]

end Langlands.Global.ArthurTruncation
