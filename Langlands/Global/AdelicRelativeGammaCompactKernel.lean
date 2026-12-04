import Langlands.Global.AdelicLeviTranslateDifferencePolyExp
import Langlands.Global.AdelicLeviCompactFibreIntegrability
import Langlands.Global.ArthurRelativeTruncationFiniteSum

/-! # Compact averaging of the fixed-displacement Levi kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "H₀" => height hi hK hρ

set_option quotPrecheck false

local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "dk" => compactHaarProbability F G K hK.isCompact

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "low[" P "]" => (Fam).intrinsicStandardFamily Q[P]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "Γ[" P "," R "," h "]" => parabolicRationalNormOneSubgroup ((low[P]).p L[P,R,h])
local notation "μR[" P "," R "," h "]" => LeftCosetSpace.haarQuotientMeasure Γ[P,R,h]
  (isDiscrete_parabolicRationalNormOneSubgroup ((low[P]).p L[P,R,h]))

omit [Mono i.hom.hom.left] in
/-- The lower rational quotient inherits an s-finite measure from Haar
measure on the upper norm-one Levi. -/
theorem relativeLeviHaarQuotient_sFinite (R P : Finset Roots) (hle : Q[R] ≤ Q[P]) :
    SFinite μR[P,R,hle] := by
  let : SigmaCompactSpace (normOneSubgroup F (M[P])) :=
    (isClosed_normOneSubgroup F (M[P])).sigmaCompactSpace
  unfold LeftCosetSpace.haarQuotientMeasure LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
  infer_instance

/-- Relative truncation commutes with right translation by an element of
its Iwasawa compact subgroup. -/
theorem relativeTruncation_mul_compact (R : Finset Roots) (Tp : V T) (φ : Points → ℂ)
    (x : Points) (k : K) :
    relativeTruncation hG hi D hK hρ R Tp φ (x * k.val) =
      relativeTruncation hG hi D hK hρ R Tp (fun y => φ (y * k.val)) x := by
  have hH (y : Points) : H₀ (y * k.val) = H₀ y := by
    rw [height, hK.height_mul_right _ k.property, ← height]
  have hct (J : Finset Roots) (y : Points) :
      constantTerm F i ν (J : Set Roots) φ (y * k.val) =
        constantTerm F i ν (J : Set Roots) (fun u => φ (u * k.val)) y := by
    unfold constantTerm AdelicGroupPoints.subgroupConstantTerm
    congr 1
    funext n
    exact congrArg φ (mul_assoc _ _ _).symm
  unfold relativeTruncation
  refine Finset.sum_congr rfl fun J _ => congrArg (_ * ·) ?_
  refine tsum_congr fun c => ?_
  rw [← mul_assoc, hct, hH]

set_option maxHeartbeats 3200000 in
/-- Compact pointwise continuous families obtained by applying relative
truncation to an automorphic form have finite-dimensional right compact
span. This gives joint absolute integrability of the single-truncation
pairing whenever each compact fibre is integrable. The multiplier can
be any function of the inner variable. -/
theorem integrable_compact_relativePairing_of_fibres {Y : Type*} [MeasurableSpace Y]
    (dy : Measure Y) [SFinite dy] (hKmax : IsMaximalCompactSubgroup F G K)
    {R P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) (Tp : V T)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    {φ ψ : Points → ℂ} (hφ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ)
    (hψ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ) (x : Y → Points) (W : Y → ℂ)
    (hint : ∀ k : K, Integrable (fun y => relativeTruncation hG hi D hK hρ R Tp φ (x y * k.val) *
      W y * (starRingEnd ℂ) (ψ (x y * k.val))) dy) :
    Integrable (fun z : K × Y => relativeTruncation hG hi D hK hρ R Tp φ (x z.2 * z.1.val) *
      W z.2 * (starRingEnd ℂ) (ψ (x z.2 * z.1.val))) ((dk).prod dy) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨Lφ, hLφ, hfφ⟩ := hφ.2.1.2.2
  obtain ⟨Lψ, hLψ, hfψ⟩ := hψ.2.1.2.2
  obtain ⟨n, kφ, a, ha, _, hdecφ⟩ := exists_maximalCompact_rightTranslate_decomposition K hKmax
    hφ.2.1.1 hφ.2.2.1 Lφ hLφ hfφ
  obtain ⟨m, kψ, b, hb, _, hdecψ⟩ := exists_maximalCompact_rightTranslate_decomposition K hKmax
    hψ.2.1.1 hψ.2.2.1 Lψ hLψ hfψ
  let A (j : Fin n) (y : Y) := relativeTruncation hG hi D hK hρ R Tp φ (x y * (kφ j).val)
  have htr (k : K) (y : Y) : relativeTruncation hG hi D hK hρ R Tp φ (x y * k.val) =
      ∑ j : Fin n, a j k * A j y := by
    rw [relativeTruncation_mul_compact hG hi D hK hρ, funext (hdecφ k)]
    rw [relativeTruncation_linearCombination hG hi hν D hK hρ (hRP.trans hP) Tp Finset.univ
      (fun j => a j k) (fun j y => φ (y * (kφ j).val))]
    · simp only [A, relativeTruncation_mul_compact hG hi D hK hρ]
    · exact fun j _ => hφ.2.1.1.comp (continuous_id.mul continuous_const)
    · intro j _ S hSR
      have h := isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν (hSR.trans hRP) hP hsmooth Kinf rho hφ
      intro a ha' z
      simpa only [mul_assoc] using h a ha' (z * (kφ j).val)
  let C (ij : Fin n × Fin m) (y : Y) := A ij.1 y * W y * (starRingEnd ℂ) (ψ (x y * (kψ ij.2).val))
  let V := Submodule.span ℂ (Set.range C)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range C)
  let f (k : K) (y : Y) := relativeTruncation hG hi D hK hρ R Tp φ (x y * k.val) *
    W y * (starRingEnd ℂ) (ψ (x y * k.val))
  have hsum (k : K) : f k = ∑ ij : Fin n × Fin m, (a ij.1 k * (starRingEnd ℂ) (b ij.2 k)) • C ij := by
    funext y
    simp only [f, htr, hdecψ k (x y), map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, C, map_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hV (k : K) : f k ∈ V := by
    rw [hsum]
    exact V.sum_mem fun ij _ => V.smul_mem _ (Submodule.subset_span ⟨ij, rfl⟩)
  have hf (y : Y) : Continuous fun k => f k y := by
    simp_rw [hsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun ij _ => ((ha ij.1).mul (Complex.continuous_conj.comp (hb ij.2))).mul continuous_const
  exact (Langlands.Analysis.integrable_compactProduct_of_ae_fibres dk dy V f hV hf (ae_of_all _ hint)).2

set_option maxHeartbeats 1200000 in
theorem integrable_relativeLeviGammaKernel_compact {R P : Finset Roots}
    (hKmax : IsMaximalCompactSubgroup F G K) (hle : Q[R] ≤ Q[P])
    (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) (Tp X : V T)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    {φ ψ : Points → ℂ} (hφ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ)
    (hψ : (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ)
    (hint : ∀ g : K, Integrable (fun q : LeftCosetSpace Γ[P,R,hle] =>
      relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P Tp φ ψ g 1 X q.out) μR[P,R,hle]) :
    Integrable (fun p : K × LeftCosetSpace Γ[P,R,hle] =>
      relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P Tp φ ψ p.1 1 X p.2.out)
      ((dk).prod μR[P,R,hle]) := by
  let := relativeLeviHaarQuotient_sFinite hG hi hν R P hle
  let x (q : LeftCosetSpace Γ[P,R,hle]) := incl[P] q.out.val
  let W (q : LeftCosetSpace Γ[P,R,hle]) := (gammaPrime hG hi ν D R P (H₀ (x q) - Tp) X : ℂ)
  have h (g : K) (q : LeftCosetSpace Γ[P,R,hle]) :
      relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P Tp φ ψ g 1 X q.out =
        relativeTruncation hG hi D hK hρ R Tp φ (x q * g.val) * W q *
          (starRingEnd ℂ) (ψ (x q * g.val)) := by
    rw [relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ]
    change _ * (gammaPrime hG hi ν D R P (H₀ (x q * g.val) - Tp) X : ℂ) * _ = _
    rw [height, hK.height_mul_right _ g.property, ← height]
  exact (integrable_compact_relativePairing_of_fibres hG hi hν D hK hρ μR[P,R,hle] hKmax hP hRP Tp
    rho hsmooth hφ hψ x W (fun g => (hint g).congr (ae_of_all _ (h g)))).congr
    (ae_of_all _ fun p => (h p.1 p.2).symm)

end Langlands.Global.ArthurTruncation
