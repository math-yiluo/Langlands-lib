import Langlands.Global.AdelicLeviLinearPairingTranslation
import Langlands.Global.AdelicRelativeGammaConvergenceDomain

/-! # The zero exponent of the compact-averaged one-factor pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative Langlands.Analysis Langlands.Analysis.Meromorphic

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
local notation "dk" => compactHaarProbability F G K hK.isCompact

set_option quotPrecheck false

local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "ωSpace" => V T →ₗ[ℝ] ℂ

local notation "Q[" P "]" => (Fam).finsetIndex P
local notation "M[" P "]" => (Fam).M Q[P]
local notation "low[" P "]" => (Fam).intrinsicStandardFamily Q[P]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "Param[" R "]" => ComplexCharacterParameter F ((Fam).P Q[R])

/-- The order on the lower standard parabolic indices associated to a member
of the powerset. -/
theorem lowerLeviFinsetIndex_le {P : Finset Roots} (R : P.powerset) : Q[R.val] ≤ Q[P] :=
  Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.mem_powerset.mp R.property))

local notation "L[" P "," R "]" => (Fam).intrinsicStandardIndex Q[P] Q[(R).val]
  (lowerLeviFinsetIndex_le hG hi hν R)
local notation "pM[" P "," R "]" => (low[P]).p L[P,R]
local notation "Γ[" P "," R "]" => parabolicRationalNormOneSubgroup pM[P,R]
local notation "μR[" P "," R "]" => LeftCosetSpace.haarQuotientMeasure Γ[P,R]
  (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R])

/-- The compact average of the one-factor truncation pairing on the norm-one Levi. -/
def relativeLeviLinearPairingAverage (P : Finset Roots) (T₂ : V T) (φ ψ : Points → ℂ) : ℂ :=
  ∫ g : K, relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P T₂ φ ψ g 1 ∂dk

/-- The lower-parabolic norm-one kernel whose weighted extension occurs in the
Levi pairing. The outer compact variable is integrated with Haar probability. -/
def normOneLeviTwistedTerm {P : Finset Roots} (R : P.powerset) (Tp : V T)
    (φ ψ : Points → ℂ) (ω : ωSpace) (z : K × LeftCosetSpace Γ[P,R]) : ℂ :=
  leviPairingKernel hG hi D hK hρ R.val P Tp ω φ ψ (incl[P] z.2.out.val) z.1.val

set_option maxHeartbeats 3650000 in
/-- The untwisted one-factor pairing is integrable in the ambient compact
variable whenever the fixed-displacement unfolded kernels are integrable
on each compact slice. -/
theorem integrable_relativeLeviLinearPairing_compact (P : Finset Roots)
    (hP : P ⊆ simpleFinset ν hG hi) (hKmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    {φ ψ : Points → ℂ}
    (hφ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ) (hψ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ)
    (Tp X : V T)
    (hint : ∀ (R : P.powerset) (Y : V T) (g : K), Integrable (fun q : LeftCosetSpace Γ[P,R] =>
      relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ g 1 Y q.out) μR[P,R]) :
    Integrable (fun g : K =>
      relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g 1) dk := by
  letI (R : P.powerset) : SFinite μR[P,R] :=
    relativeLeviHaarQuotient_sFinite hG hi hν R.val P (lowerLeviFinsetIndex_le hG hi hν R)
  let Fγ (R : P.powerset) (z : K × LeftCosetSpace Γ[P,R]) :=
    relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ z.1 1 X z.2.out
  have hΓ (R : P.powerset) : Integrable (Fγ R) ((dk).prod μR[P,R]) :=
    integrable_relativeLeviGammaKernel_compact hG hi hν D hK hρ hKmax
      (lowerLeviFinsetIndex_le hG hi hν R) hP (Finset.mem_powerset.mp R.property) Tp X
      rho hsmooth hφ hψ (hint R X)
  have hφinv := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (Finset.Subset.rfl) hφ.1).1
  have hψinv := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (Finset.Subset.rfl) hψ.1).1
  have hφloc : IsLocallyBoundedInvariant
      (parabolicRationalImage (Standard.parabolicHom i ν (P : Set Roots))) φ :=
    ⟨hφ.2.1.1.measurable, fun A hA => hA.exists_bound_of_continuousOn hφ.2.1.1.continuousOn, by
      rw [parabolicRationalImage_eq_rationalImage]
      exact hφinv⟩
  have hslice (g : K) :
      relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g 1 =
        ∑ R : P.powerset, ∫ q, Fγ R (g, q) ∂μR[P,R] :=
    leviRightTranslatePeriod hG hi hν D hK hρ P hP Tp (Tp + X) φ ψ hφloc hψ.2.1.1.measurable
      hψinv g 1 (fun R Y => (hint R Y g).congr (ae_of_all _ fun q =>
        relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ Tp φ ψ g Y q.out))
  exact (integrable_finsetSum _ (fun R _ => (hΓ R).integral_prod_left)).congr (ae_of_all _ fun g => (hslice g).symm)

set_option maxHeartbeats 6800000 in
/-- The compact-averaged one-factor pairing at `T + X` differs from the
value at zero of the continued norm-one Levi integral by a finite sum of
polynomial exponentials in `X` having no zero exponent. -/
theorem exists_relativeLeviLinearPairingAverage_zeroCoefficient (P : Finset Roots)
    (hP : P ⊆ simpleFinset ν hG hi) (hKmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) :
    ∃ c₀ : ℝ, ∀ {φ ψ : Points → ℂ},
      (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ → (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ →
      ∀ (Tp : V T), (∀ α ∈ Δ, c₀ < eval T α Tp) →
      ∀ (k k' : P.powerset → ℕ) (n : ℕ)
        (lam : ∀ R : P.powerset, Fin (k R) → Param[R.val])
        (lam' : ∀ R : P.powerset, Fin (k' R) → Param[R.val])
        (f : ∀ R : P.powerset, Fin (k R) → Points → ℂ)
        (f' : ∀ R : P.powerset, Fin (k' R) → Points → ℂ),
      (∀ (R : P.powerset) (j : Fin (k R)), (Fam).HasPolynomialOrbit Q[R.val] (lam R j) n (f R j)) →
      (∀ (R : P.powerset) (j : Fin (k' R)), (Fam).HasPolynomialOrbit Q[R.val] (lam' R j) n (f' R j)) →
      (∀ R : P.powerset, (Fam).constantTerm Q[R.val] φ = ∑ j, f R j) →
      (∀ R : P.powerset, (Fam).constantTerm Q[R.val] ψ = ∑ j, f' R j) →
      (∀ R : P.powerset, HasRegularRelativePairLabels hG hi hν D (SQ := P) (lam R) (lam' R)) →
      (∀ (R : P.powerset) (X : V T) (g : K), Integrable (fun q : LeftCosetSpace Γ[P,R] =>
        relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ g 1 X q.out) μR[P,R]) →
      ∃ (C : ωSpace → ℂ) (U : Set ωSpace) (B : ℝ), IsMeromorphicInCoordinatesOn C U ∧ 0 ∈ U ∧
        (∀ ω ∈ negativeCorootParameters ν D B,
          (∀ R : P.powerset, Integrable (normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω) ((dk).prod μR[P,R])) →
          C ω = ∑ R : P.powerset, ∫ z, normOneLeviTwistedTerm hG hi hν D hK hρ R Tp φ ψ ω z ∂((dk).prod μR[P,R])) ∧
        ∃ (S : Finset ωSpace) (b : ℕ), 0 ∉ S ∧
          IsPolyExpWithin (↑S : Set ωSpace) b (fun X => relativeLeviLinearPairingAverage hG hi hν D hK hρ P
            (Tp + X) φ ψ - C 0) := by
  have hRP (R : P.powerset) : R.val ⊆ P := Finset.mem_powerset.mp R.property
  choose c₀ hc₀ using fun R : P.powerset =>
    exists_relativeGammaShellContinuation hG hi hν D hK hρ hKmax rho hsmooth hrho
      (lowerLeviFinsetIndex_le hG hi hν R) hP (hRP R)
  let c := (Finset.univ : Finset P.powerset).sup' ⟨⟨∅, Finset.empty_mem_powerset _⟩, Finset.mem_univ _⟩ c₀
  refine ⟨c, fun {φ ψ} hφ hψ Tp hTp k k' n lam lam' f f' hf hf' hdec hdec' hedge hint => ?_⟩
  have hc (R : P.powerset) : c₀ R ≤ c := Finset.le_sup' c₀ (Finset.mem_univ R)
  choose C U hCU hU hval b hshape using fun R => hc₀ R hφ hψ Tp
    (fun α ha => (hc R).trans_lt (hTp α ha)) (lam R) (lam' R) (f R) (f' R)
      (hf R) (hf' R) (hdec R) (hdec' R) (hedge R) (hint R)
  let hPs : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
  choose B hB hconv using fun R : P.powerset =>
    exists_negativeCorootParameters_relativeGammaShellConvergence hG hi hν D (hRP R) hPs (lam R) (lam' R)
  let Btot := ∑ R, B R
  let Ctot (ω : ωSpace) := ∑ R, C R ω
  let Utot : Set ωSpace := ⋂ R, U R
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hUtot := isOpenDenseInCoordinates_iInter_of_finite fun R => (hCU R).isOpenDenseInCoordinates
  have hmer : IsMeromorphicInCoordinatesOn Ctot Utot := by
    have h := IsMeromorphicInCoordinatesOn.sum (Finset.univ : Finset P.powerset) hUtot fun R _ =>
      (hCU R).congr_mono hUtot (Set.iInter_subset U R) fun _ _ => rfl
    convert h using 1
    funext ω
    exact (Finset.sum_apply ..).symm
  refine ⟨Ctot, Utot, Btot, hmer, Set.mem_iInter.mpr hU, ?_, ?_⟩
  · intro ω hω hInt
    refine Finset.sum_congr rfl fun R _ => ?_
    have hB' : B R ≤ Btot := Finset.single_le_sum (fun R _ => hB R) (Finset.mem_univ R)
    exact (hval R ω (hconv R ω (fun α => (hω α).trans_le (neg_le_neg hB'))) (hInt R)).symm
  · let expR (R : P.powerset) := (properRelativeGammaExponents_finite hG hi hν D
      (SQ := P) (lam R) (lam' R)).toFinset
    letI (R : P.powerset) : SFinite μR[P,R] :=
      relativeLeviHaarQuotient_sFinite hG hi hν R.val P (lowerLeviFinsetIndex_le hG hi hν R)
    let S := (Finset.univ : Finset P.powerset).biUnion expR
    have h₀ : 0 ∉ S := by
      intro hz
      obtain ⟨R, _, hR⟩ := Finset.mem_biUnion.mp hz
      exact zero_notMem_properRelativeGammaExponents hG hi hν D (hRP R) hP (hedge R)
        ((Set.Finite.mem_toFinset _).mp hR)
    let bound := ∑ R, b R
    have hb (R : P.powerset) : b R ≤ bound := Finset.single_le_sum (fun R _ => Nat.zero_le _) (Finset.mem_univ R)
    let Fγ (R : P.powerset) (X : V T) (z : K × LeftCosetSpace Γ[P,R]) :=
      relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ z.1 1 X z.2.out
    have hterm (R : P.powerset) : IsPolyExpWithin (↑S : Set ωSpace) bound
        (fun X => (∫ z, Fγ R X z ∂((dk).prod μR[P,R])) - C R 0) :=
      ((hshape R).mono_exponents (fun L hL => Finset.mem_biUnion.mpr ⟨R, Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr hL⟩)).mono_bound (hb R)
    refine ⟨S, (Finset.univ : Finset P.powerset).card * bound, h₀,
      (IsPolyExpWithin.finset_sum (Finset.univ : Finset P.powerset) (fun R _ => hterm R)).congr ?_⟩
    intro X
    have hΓ (R : P.powerset) : Integrable (Fγ R X) ((dk).prod μR[P,R]) :=
      integrable_relativeLeviGammaKernel_compact hG hi hν D hK hρ hKmax
        (lowerLeviFinsetIndex_le hG hi hν R) hP (hRP R) Tp X rho hsmooth hφ hψ (hint R X)
    have hφloc : IsLocallyBoundedInvariant
        (parabolicRationalImage (Standard.parabolicHom i ν (P : Set Roots))) φ := by
      refine ⟨hφ.2.1.1.measurable, fun A hA => hA.exists_bound_of_continuousOn hφ.2.1.1.continuousOn, ?_⟩
      rw [parabolicRationalImage_eq_rationalImage]
      exact (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (Finset.Subset.rfl) hφ.1).1
    have hψinv := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (Finset.Subset.rfl) hψ.1).1
    have hslice (g : K) : relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g 1 =
        ∑ R : P.powerset, ∫ q, Fγ R X (g, q) ∂μR[P,R] := by
      exact leviRightTranslatePeriod hG hi hν D hK hρ P hP Tp (Tp + X) φ ψ hφloc hψ.2.1.1.measurable
        hψinv g 1 (fun R Y => (hint R Y g).congr (ae_of_all _ fun q =>
          relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ Tp φ ψ g Y q.out))
    simp only [Finset.sum_sub_distrib, Ctot, relativeLeviLinearPairingAverage, hslice]
    rw [integral_finsetSum _ (fun R _ => (hΓ R).integral_prod_left)]
    refine congrArg (· - Ctot 0) ?_
    exact Finset.sum_congr rfl fun R _ => integral_prod _ (hΓ R)

end Langlands.Global.ArthurTruncation
