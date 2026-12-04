import Langlands.Analysis.PolynomialExponentialSpace
import Langlands.Global.AdelicRelativeGammaSplitDifference

/-! # The polynomial-exponential density in the lower split coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurParabolicSpaces ArthurRelative
open Langlands.Analysis (polyExpSpace polyExpCombination_apply)
open Langlands.Analysis.ConeIntegral (coneEquiv bvec)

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
local notation "low[" R "]" => (Fam).intrinsicStandardFamily Q[R]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "H₀" => height hi hK hρ
local notation "Param[" R "]" => ComplexCharacterParameter F ((Fam).P Q[R])

/-- The product exponent prior to its restriction to the relative split
space. Subtracting twice the half modulus accounts for the split measure. -/
def relativeGammaPairExponent (R : Finset Roots) (x y : Param[R]) : V T →ₗ[ℝ] ℂ :=
  (complexParameterPairing F ((Fam).P Q[R])
    (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F ((Fam).P Q[R]))).comp
      (toCharacterDual F i ν Q[R].val)

/-- The split density after averaging the second function over the lower
radical, before either relative cutoff is inserted. -/
def relativeGammaSplitProfile {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (hle : Q[R] ≤ Q[P]) (Tp : V T)
    (φ ψ : Points → ℂ) (y : Points) (x : (P \ R : Finset Roots) → ℝ) : ℂ :=
  let chart := Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hP hle)
  let q := incl[P] ((low[P]).relativeSplitAdelicPoint L[P,R,hle] (chart x)) * y
  ((((low[P]).relativeSplitCoordinateDensity L[P,R,hle] (chart x)).toReal : ℝ) : ℂ) *
    (relativeTruncation hG hi D hK hρ R Tp φ q * (starRingEnd ℂ) ((Fam).constantTerm Q[R] ψ q))

set_option maxHeartbeats 2600000 in
/-- The split profiles lie in one bounded-degree space with the restricted
normalized pair exponents. The bounds and exponents are independent of
the remaining shell variables. -/
theorem relativeGammaSplitProfile_mem_polyExpSpace {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) (hle : Q[R] ≤ Q[P])
    (hPs : (P : Set Roots) ⊆ Δ) (Tp : V T) {φ ψ : Points → ℂ} (hφ : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((Fam).p Q[P])
      ((Fam).iU Q[P]) ((Fam).l Q[P])) φ)
    {k k' n : ℕ} {lam : Fin k → Param[R]} {lam' : Fin k' → Param[R]}
    {f : Fin k → Points → ℂ} {f' : Fin k' → Points → ℂ}
    (hf : ∀ j, (Fam).HasPolynomialOrbit Q[R] (lam j) n (f j))
    (hf' : ∀ j, (Fam).HasPolynomialOrbit Q[R] (lam' j) n (f' j))
    (hdec : (Fam).constantTerm Q[R] φ = ∑ j, f j)
    (hdec' : (Fam).constantTerm Q[R] ψ = ∑ j, f' j) (y : Points) :
    relativeGammaSplitProfile hG hi hν D hK hρ hP hle Tp φ ψ y ∈
      polyExpSpace (fun jj : Fin k × Fin k' =>
        (relativeGammaPairExponent hG hi hν R (lam jj.1) (lam' jj.2)).comp
          (splitCoordinateVector hG hi ν D R P hPs)) (n + n) := by
  obtain ⟨p, q, hp, hq, hexp⟩ := relativeTruncation_mul_conj_constantTerm_expansion hG hi hν D hK hρ
    hRP hP Tp hφ hinv hf hf' hdec hdec' y
  let X := (P \ R : Finset Roots) → ℝ
  let v : X →ₗ[ℝ] V T := splitCoordinateVector hG hi ν D R P hPs
  let Lc : X →ₗ[ℝ] RealCharacterDual F ((Fam).P Q[R]) :=
    (toCharacterDual F i ν Q[R].val).comp v
  let pol (jj : Fin k × Fin k') (x : X) := p jj.1 (Lc x) * (starRingEnd ℂ) (q jj.2 (Lc x))
  have hpol (jj : Fin k × Fin k') : pol jj ∈ polynomialFunctions X (n + n) :=
    Langlands.Analysis.PolyExpLimit.mul_mem_pol (polynomialFunctions_comp_linear Lc (hp jj.1))
      (polynomialFunctions_conj (polynomialFunctions_comp_linear Lc (hq jj.2)))
  refine ⟨fun jj => ⟨pol jj, hpol jj⟩, ?_⟩
  funext x
  rw [polyExpCombination_apply, Fintype.sum_prod_type]
  unfold relativeGammaSplitProfile
  dsimp only
  obtain ⟨a, ha, hpt, hH, _, hδ⟩ := relativeSplitPoint_spec hG hi hν D hK hρ hP hRP hle hPs x
  rw [hpt, hδ]
  conv_rhs => rw [mul_comm]
  have hlog : characterLog F ((Fam).P Q[R]) a = Lc x := by
    rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[R] a, hH]
    rfl
  have he := hexp ⟨a, ha⟩
  dsimp only at he
  rw [hlog] at he
  rw [he]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [parameterPower, hlog, relativeGammaPairExponent, pol, LinearMap.comp_apply, Lc]
  exact mul_comm _ _

set_option maxHeartbeats 1700000 in
theorem relativeGammaPairExponent_ne_zero_on_allRoot {R P : Finset Roots} (hRP : R ⊆ P)
    (hPs : (P : Set Roots) ⊆ Δ) {k k' : ℕ}
    {lam : Fin k → Param[R]} {lam' : Fin k' → Param[R]}
    (hedge : HasRegularRelativePairLabels hG hi hν D (SQ := P) lam lam')
    (jj : Fin k × Fin k') (α : (P \ R : Finset Roots)) :
    relativeGammaPairExponent hG hi hν R (lam jj.1) (lam' jj.2)
      (splitCoordinateVector hG hi ν D R P hPs
        (coneEquiv (mixed_bijective hG hi D hν hRP hPs) Finset.univ (bvec α))) ≠ 0 := by
  let v := splitCoordinateVector hG hi ν D R P hPs
  let p := coneEquiv (mixed_bijective hG hi D hν hRP hPs) Finset.univ (bvec α)
  let H := -(v p)
  have he := allRootCone_normalizedEdge hG hi D hν hRP hPs α
  change (∀ β ∈ R, eval T β H = 0) ∧ levelProjection hG hi ν D (P : Set Roots) H = 0 ∧ _ at he
  have h := hedge jj.1 jj.2 α.val (Finset.mem_sdiff.mp α.property).1
    (Finset.mem_sdiff.mp α.property).2 H he.1 he.2.1 he.2.2
  change (relativeGammaPairExponent hG hi hν R (lam jj.1) (lam' jj.2))
    (H - levelProjection hG hi ν D (P : Set Roots) H) ≠ 0 at h
  simpa only [he.2.1, sub_zero, H, map_neg, neg_ne_zero, v, p] using h

end Langlands.Global.ArthurTruncation
