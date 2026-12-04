import Langlands.Global.AdelicLeviTranslateDifferencePolyExp

/-! # Right translation of the linear truncation pairing on a Levi slice -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurParabolicSpaces
open Langlands.Analysis (IsPolyExpWithin)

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

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "A₁[" P "]" => normOneSubgroup F (M[P])
local notation "UQ[" P "]" => NormOneRationalQuotient F (M[P])
local notation "μQ[" P "]" => normOneRationalQuotientHaarMeasure F (M[P])
local notation "H₀" => height hi hK hρ
local notation "Std[" R "]" => Standard.parabolicHom i ν (R : Set Roots)
local notation "Λ[" R "," t "]" => relativeTruncation hG hi D hK hρ R t
local notation "Inv[" R "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[R]) ((Fam).iU Q[R]) ((Fam).l Q[R])) f

omit [NumberField F] [Mono i.hom.hom.left] in
include hν in
private theorem lowerFinsetIndex_le {P : Finset Roots} (R : P.powerset) :
    Q[R.val] ≤ Q[P] :=
  Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.mem_powerset.mp R.property))

local notation "L[" P "," R "]" =>
  (Fam).intrinsicStandardIndex Q[P] Q[(R).val] (lowerFinsetIndex_le hG hi hν R)
local notation "pM[" P "," R "]" => ((Fam).intrinsicStandardFamily Q[P]).p L[P,R]
local notation "Γ[" P "," R "]" => parabolicRationalNormOneSubgroup pM[P,R]
local notation "μR[" P "," R "]" =>
  LeftCosetSpace.haarQuotientMeasure Γ[P,R] (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R])

/-- The linear truncation pairing on the compact slice at `g`, with both
functions right translated by the inverse of `s` on the Levi. -/
def relativeLeviRightTranslatedLinearPairing (P : Finset Roots) (T₂ : V T) (φ ψ : Points → ℂ)
    (g : K) (s : A₁[P]) : ℂ :=
  let t := g.val⁻¹ * incl[P] s.val * g.val
  ∫ q : UQ[P],
    Λ[P,T₂] (fun x => φ (x * t⁻¹)) (incl[P] q.out.val * g.val) *
      (starRingEnd ℂ) (ψ (incl[P] q.out.val * g.val * t⁻¹)) ∂μQ[P]

set_option maxHeartbeats 1300000 in
/-- The difference between the translated linear pairing and the original
one has a common finite set of nonzero exponents and a degree bound
fixed by the labels and the input polynomial degree. -/
def RelativeLeviLinearPairingTranslationStatement : Prop :=
  ∀ (P : Finset Roots), P ⊆ simpleFinset ν hG hi →
  ∀ (k k' : P.powerset → ℕ) (n : ℕ)
    (lam : ∀ R : P.powerset, Fin (k R) → ComplexCharacterParameter F ((Fam).P Q[R.val]))
    (lam' : ∀ R : P.powerset, Fin (k' R) → ComplexCharacterParameter F ((Fam).P Q[R.val])),
    (∀ R : P.powerset, HasRegularRelativePairLabels hG hi hν D (SQ := P) (SR := R.val) (lam R) (lam' R)) →
  ∃ (S : Finset (V T →ₗ[ℝ] ℂ)), 0 ∉ S ∧ ∃ d : ℕ,
  ∀ (Tp : V T) (φ ψ : Points → ℂ), Continuous φ → Inv[P,φ] → Continuous ψ → Inv[P,ψ] →
  ∀ (f : ∀ R, Fin (k R) → Points → ℂ) (f' : ∀ R, Fin (k' R) → Points → ℂ),
    (∀ (R : P.powerset) (j : Fin (k R)), (Fam).HasPolynomialOrbit Q[R.val] (lam R j) n (f R j)) →
    (∀ (R : P.powerset) (j : Fin (k' R)), (Fam).HasPolynomialOrbit Q[R.val] (lam' R j) n (f' R j)) →
    (∀ R : P.powerset, (Fam).constantTerm Q[R.val] φ = ∑ j, f R j) →
    (∀ R : P.powerset, (Fam).constantTerm Q[R.val] ψ = ∑ j, f' R j) →
  ∀ g : K,
    (∀ (R : P.powerset) (X : V T), Integrable
      (fun q : LeftCosetSpace Γ[P,R] =>
        relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ g 1 X q.out) μR[P,R]) →
    ∀ s : A₁[P],
      IsPolyExpWithin (↑S : Set (V T →ₗ[ℝ] ℂ)) d
        (fun X => relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g s -
          relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g 1)

set_option maxHeartbeats 5000000 in
theorem relativeLeviLinearPairingTranslation :
    RelativeLeviLinearPairingTranslationStatement hG hi hν D hK hρ := by
  intro P hP k k' n lam lam' hedge
  let exps (R : P.powerset) := (properRelativeGammaExponents_finite hG hi hν D
    (SQ := P) (lam R) (lam' R)).toFinset
  let S := (Finset.univ : Finset P.powerset).biUnion exps
  have h0 : 0 ∉ S := by
    intro hz
    obtain ⟨R, _, hR⟩ := Finset.mem_biUnion.mp hz
    have hR' : 0 ∈ properRelativeGammaExponents hG hi hν D (SQ := P) (lam R) (lam' R) :=
      (properRelativeGammaExponents_finite hG hi hν D (SQ := P) (lam R) (lam' R)).mem_toFinset.mp hR
    exact zero_notMem_properRelativeGammaExponents hG hi hν D (Finset.mem_powerset.mp R.2)
      hP (hedge R) hR'
  choose d hd using fun R : P.powerset =>
    relativeLeviGammaTranslateDifference_isPolyExpWithin hG hi hν D hK hρ
      (lowerFinsetIndex_le hG hi hν R) hP (Finset.mem_powerset.mp R.2) (n := n) (hedge R)
  let bound := ∑ R, d R
  refine ⟨S, h0, (Finset.univ : Finset P.powerset).card * bound,
    fun Tp φ ψ hφc hφ hψc hψ f f' hf hf' hdec hdec' g hint s => ?_⟩
  have hφinv := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP subset_rfl hφ).1
  have hψinv := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP subset_rfl hψ).1
  have hφloc : IsLocallyBoundedInvariant (parabolicRationalImage Std[P]) φ := by
    refine ⟨hφc.measurable, fun C hC => hC.exists_bound_of_continuousOn hφc.continuousOn, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ x
    exact hφinv r.val ((mem_parabolicRationalSubgroup_iff r).mp hr) x
  let term (R : P.powerset) (s : A₁[P]) (X : V T) :=
    ∫ q : LeftCosetSpace Γ[P,R],
      relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ g s.val X q.out ∂μR[P,R]
  have hsum (s : A₁[P]) (X : V T) :
      relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g s =
        ∑ R : P.powerset, term R s X := by
    exact leviRightTranslatePeriod hG hi hν D hK hρ P hP Tp (Tp + X) φ ψ hφloc
      hψc.measurable hψinv g s (fun R Y =>
        (hint R Y).congr (ae_of_all _ fun q =>
          relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ Tp φ ψ g Y q.out))
  have hterm (R : P.powerset) :
      IsPolyExpWithin (↑S : Set (V T →ₗ[ℝ] ℂ)) (d R) (fun X => term R s X - term R 1 X) := by
    refine (hd R Tp hφc hφ hψc hψ (hf R) (hf' R) (hdec R) (hdec' R) g (hint R) s.val).mono_exponents ?_
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨R, Finset.mem_univ _,
      (properRelativeGammaExponents_finite hG hi hν D (SQ := P) (lam R) (lam' R)).mem_toFinset.mpr ha⟩
  have hbound (R : P.powerset) : d R ≤ bound :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ R)
  refine (IsPolyExpWithin.finset_sum (Finset.univ : Finset P.powerset)
    (fun R _ => (hterm R).mono_bound (hbound R))).congr fun X => ?_
  rw [Finset.sum_sub_distrib, hsum, hsum]

end Langlands.Global.ArthurTruncation
