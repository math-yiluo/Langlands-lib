import Langlands.Global.AdelicRelativeTruncationGammaTermSplitIntegral
import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableStatement
import Langlands.Analysis.PolynomialExponentialSpace
import Langlands.Global.AdelicIwasawaProof

/-! # The Levi pairing of a `Γ'` term is polynomial exponential

For standard parabolic subgroups `R ⊆ Q`, the integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` of
`m ↦ Λ^{T,R} φ(m g) Γ'^Q_R(H_0(m g) − T, X) conj(ψ(m g))` is, when integrable, a polynomial
exponential function of `X` with the exponents `relativeGammaTermExponent` (Arthur 1981, *The trace
formula in invariant form*, §2, pp.15–17). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme AdelicGroupPoints RealTorusSpace ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
set_option quotPrecheck false in
local notation "low[" SQ "]" => (𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)
set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h
set_option quotPrecheck false in
local notation "Λ[" SQ "," SR "," h "]" => parabolicRationalNormOneSubgroup
  (((𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)).p
    ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h))

open scoped Classical in
/-- The index set of the exponents of a `Γ'` term: intermediate sets `SR ⊆ SR' ⊆ SQ` and pairs of
labels. -/
abbrev GammaTermExponentIndex (SR SQ : Finset Roots) (k k' : ℕ) :=
  {SR' : Finset Roots // SR' ∈ SQ.powerset.filter (SR ⊆ ·)} × Fin k × Fin k'

variable (ν) in
/-- The exponents `relativeGammaTermExponent SQ SR' R λ_j λ'_{j'}` of a `Γ'` term. -/
def gammaTermExponents [IsAffine G.X.left] (SR SQ : Finset Roots) {k k' : ℕ}
    (lam : Fin k → ComplexCharacterParameter F ((𝓕).P Q[SR]))
    (lam' : Fin k' → ComplexCharacterParameter F ((𝓕).P Q[SR])) :
    GammaTermExponentIndex SR SQ k k' → V T →ₗ[ℝ] ℂ := fun e =>
  relativeGammaTermExponent F i ν hG hi hν D (SQ : Set Roots) (e.1.1 : Set Roots) Q[SR]
    (lam e.2.1) (lam' e.2.2)

open scoped Classical in
/-- The exponents of `gammaTermExponents` are the forms of the statement. -/
theorem range_gammaTermExponents [IsAffine G.X.left] {SR SQ : Finset Roots} {k k' : ℕ}
    (lam : Fin k → ComplexCharacterParameter F ((𝓕).P Q[SR]))
    (lam' : Fin k' → ComplexCharacterParameter F ((𝓕).P Q[SR])) :
    Set.range (gammaTermExponents ν hG hi hν D SR SQ lam lam') =
      {ℓ | ∃ (SR' : Finset Roots) (_ : SR ⊆ SR') (_ : SR' ⊆ SQ) (j : Fin k) (j' : Fin k'),
        ℓ = relativeGammaTermExponent F i ν hG hi hν D (SQ : Set Roots) (SR' : Set Roots) Q[SR]
          (lam j) (lam' j')} := by
  ext ℓ
  constructor
  · rintro ⟨⟨⟨SR', hSR'⟩, j, j'⟩, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hSR'
    exact ⟨SR', h2, Finset.mem_powerset.mp h1, j, j', rfl⟩
  · rintro ⟨SR', h1, h2, j, j', rfl⟩
    exact ⟨⟨⟨SR', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h2, h1⟩⟩, j, j'⟩, rfl⟩

omit [NumberField F] in
open scoped Classical in
/-- At most `2^{|SQ|} k k'` exponents. -/
theorem card_gammaTermExponentIndex_le (SR SQ : Finset Roots) (k k' : ℕ) :
    Fintype.card (GammaTermExponentIndex SR SQ k k') ≤ 2 ^ SQ.card * (k * k') := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe]
  refine Nat.mul_le_mul_right _ ?_
  calc (SQ.powerset.filter (SR ⊆ ·)).card ≤ SQ.powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ SQ.card := Finset.card_powerset SQ

open scoped Classical in
/-- The split integral of `splitIntegral_isPolyExpWithin` lies in the finite-dimensional space of
polynomial exponential functions with the exponents `gammaTermExponents`. -/
theorem splitIntegral_mem_polyExpSpace [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    (hKs : (SQ : Set Roots) ⊆ Δ) (Tp : V T) {φ ψ : AdelicGroupPoints F G → ℂ}
    (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    {k k' n : ℕ} {lam : Fin k → ComplexCharacterParameter F ((𝓕).P Q[SR])}
    {lam' : Fin k' → ComplexCharacterParameter F ((𝓕).P Q[SR])}
    {f : Fin k → AdelicGroupPoints F G → ℂ} {f' : Fin k' → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j, (𝓕).HasPolynomialOrbit Q[SR] (lam j) n (f j))
    (hf' : ∀ j, (𝓕).HasPolynomialOrbit Q[SR] (lam' j) n (f' j))
    (hdec : (𝓕).constantTerm Q[SR] φ = ∑ j, f j)
    (hdec' : (𝓕).constantTerm Q[SR] ψ = ∑ j, f' j) (y : AdelicGroupPoints F G) :
    (fun X => ∫ x : (SQ \ SR : Finset Roots) → ℝ,
        ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
          (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
            x)).toReal : ℝ) : ℂ) *
        (relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) - Tp) X : ℂ) *
          (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y)))) ∈
      Langlands.Analysis.polyExpSpace (gammaTermExponents ν hG hi hν D SR SQ lam lam')
        (k * k' * (2 ^ Fintype.card (SQ \ SR : Finset Roots) * (n + n + 1))) :=
  Langlands.Analysis.mem_polyExpSpace_of_isPolyExpWithin
    (by rw [range_gammaTermExponents])
    (splitIntegral_isPolyExpWithin hG hi hν D hK hρ hSQ hRQ hle hKs Tp hc hinv hf hf' hdec hdec' y)
    (Nat.le_succ _)

/-- **The radical integral in the shell coordinates.** In the relative Iwasawa coordinates
`((n, (b, m)), k) ↦ n b m k` of `M_Q(𝔸)¹` adapted to `R ∩ M_Q`, integrating the Levi integrand of a
`Γ'` term over a fundamental domain of `U_{R,Q}(F)` in `U_{R,Q}(𝔸)` replaces `ψ` by its constant
term `ψ_R` at the point `ι(b) ι(m) ι(k) g`. -/
theorem integral_shellRadical_gammaTerm [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ]) (Tp X : V T)
    {φ ψ : Points → ℂ} (hφc : Continuous φ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ) (hψc : Continuous ψ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ) (g : Points)
    {K' : Subgroup (AdelicGroupPoints F M[SQ])}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K')
    (b : PositiveRealTorus.relativePositiveSubgroup
      ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])))
    (m : normOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle]))) (kk : K') :
    ∫ nn, (fun w : normOneSubgroup F M[SQ] =>
        relativeTruncation hG hi D hK hρ SR Tp φ
            (map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g) - Tp)
              X : ℂ) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g)))
        ((low[SQ]).shellGroupCoordinates (L[SQ, SR, hle]) hK' ((nn, (b, m)), kk))
      ∂((AdelicSubgroupPoints.normalizedHaarMeasure F M[SQ]
          (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])))).restrict
        (LeftCosetSpace.fundamentalDomain
          (AdelicSubgroupPoints.rationalSubgroup F M[SQ]
            (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))))
          (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F M[SQ]
            (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])))))) =
      relativeTruncation hG hi D hK hρ SR Tp φ
          (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) *
            (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) m.val) *
              (map F M[SQ] G ι[SQ] kk.val * g))) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK hρ (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) *
            (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) m.val) *
              (map F M[SQ] G ι[SQ] kk.val * g))) - Tp) X : ℂ) *
        (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
          (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) *
            (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) m.val) *
              (map F M[SQ] G ι[SQ] kk.val * g)))) := by
  have hval : ∀ nn : AdelicSubgroupPoints.adelicPoints F M[SQ]
      (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))),
      map F M[SQ] G ι[SQ] (((low[SQ]).shellGroupCoordinates (L[SQ, SR, hle]) hK'
          ((nn, (b, m)), kk) : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) * g =
        map F M[SQ] G ι[SQ] (nn : AdelicGroupPoints F M[SQ]) *
          (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) *
            (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) m.val) *
              (map F M[SQ] G ι[SQ] kk.val * g))) := by
    intro nn
    unfold StandardParabolicFamily.shellGroupCoordinates
    rw [ParabolicIwasawaMeasure.normOneRelativeParabolicGroupCoordinates_val]
    simp only [map_mul, mul_assoc]
  simp only [hval]
  exact setIntegral_intrinsicRadical_gammaTerm hG hi hν D hK hρ hSQ hRQ hle Tp X hφc hφinv hψc
    hψinv _

open scoped Classical in
/-- **The split-component integral in the cone coordinates.** If the coroot coordinates carry `c`
times Lebesgue measure to `da`, the integral over the relative positive split component of the
radical-integrated `Γ'` term at `ι(b) y`, against `da` with the modular density, is `c` times the
integral over `x ∈ ℝ^{SQ ∖ SR}` of `splitIntegral_isPolyExpWithin`. -/
theorem integral_shellSplit_eq [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hle : Q[SR] ≤ Q[SQ]) (Tp X : V T)
    (φ ψ : Points → ℂ) (y : Points)
    (da : Measure (PositiveRealTorus.relativePositiveSubgroup
      ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle]))))
    {c : ℝ≥0} (hchart : MeasurePreserving ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle])).symm
      (c • (volume : Measure ((low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ))) da) :
    ∫ b, (relativeTruncation hG hi D hK hρ SR Tp φ
          (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) * y) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK hρ (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) * y) - Tp)
            X : ℂ) *
        (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
          (map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
              ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
              (PositiveRealTorus.positivePointMap F ((low[SQ]).M (L[SQ, SR, hle]))
                ((low[SQ]).A (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b.val)) * y)))
      ∂(da.withDensity (ParabolicIwasawaMeasure.relativePositiveDensity ((low[SQ]).p (L[SQ, SR, hle]))
        ((low[SQ]).l (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])))) =
      ((c : ℝ) : ℂ) * ∫ x : (SQ \ SR : Finset Roots) → ℝ,
        ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
          (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
            x)).toReal : ℝ) : ℂ) *
        (relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y) - Tp) X : ℂ) *
          (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
            (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
              ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
                (Equiv.piCongrLeft (fun _ => ℝ)
                  (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y))) := by
  rw [(low[SQ]).integral_relativePositive_eq_coroot (L[SQ, SR, hle]) da hchart]
  congr 1
  rw [← (volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)).integral_comp']
  rfl

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **The Levi pairing of a `Γ'` term is polynomial exponential** (Arthur 1981, §2, pp.15–17).
Let `R ⊆ Q`, `φ`, `ψ` continuous functions on `G(𝔸)` left invariant under `Q(F) U_Q(𝔸)` with
`φ_R = ∑_{j < k} f_j`, `ψ_R = ∑_{j' < k'} f'_{j'}` (polynomial orbits of degree at most `n`, exponents
`λ_j`, `λ'_{j'}`) and `g ∈ G(𝔸)`. If for every `X` the function
`m ↦ Λ^{T,R} φ(m g) Γ'^Q_R(H_0(m g) − T, X) conj(ψ(m g))` is integrable on
`(R ∩ M_Q)(F) \ M_Q(𝔸)¹` for the quotient of the Haar measure, then its integral, as a function of
`X`, lies in the finite-dimensional space of polynomial exponential functions with the exponents
`gammaTermExponents` and degrees at most `k k' 2^{|SQ ∖ SR|} (2n + 1)`. -/
theorem leviIntegral_mem_polyExpSpace [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    {φ ψ : Points → ℂ} (hφc : Continuous φ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ) (hψc : Continuous ψ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    {k k' n : ℕ} {lam : Fin k → ComplexCharacterParameter F ((𝓕).P Q[SR])}
    {lam' : Fin k' → ComplexCharacterParameter F ((𝓕).P Q[SR])}
    {f : Fin k → AdelicGroupPoints F G → ℂ} {f' : Fin k' → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j, (𝓕).HasPolynomialOrbit Q[SR] (lam j) n (f j))
    (hf' : ∀ j, (𝓕).HasPolynomialOrbit Q[SR] (lam' j) n (f' j))
    (hdec : (𝓕).constantTerm Q[SR] φ = ∑ j, f j)
    (hdec' : (𝓕).constantTerm Q[SR] ψ = ∑ j, f' j) (g : Points)
    (hint : ∀ X : V T, Integrable (fun x : LeftCosetSpace Λ[SQ, SR, hle] =>
        relativeTruncation hG hi D hK hρ SR Tp φ
            (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) - Tp)
              X : ℂ) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g)))
      (LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _))) :
    (fun X => ∫ x : LeftCosetSpace Λ[SQ, SR, hle],
        relativeTruncation hG hi D hK hρ SR Tp φ
            (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) - Tp)
              X : ℂ) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g))
        ∂(LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _))) ∈
      Langlands.Analysis.polyExpSpace (gammaTermExponents ν hG hi hν D SR SQ lam lam')
        (k * k' * (2 ^ Fintype.card (SQ \ SR : Finset Roots) * (n + n + 1))) := by
  have hKs : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have : Module.Finite ℝ (V T) := hi.1.1.finite_realCocharacterSpace
  have : IsAffineHom ((𝓕).M Q[SQ]).X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  obtain ⟨K', hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F M[SQ]
    (low[SQ]).connectedReductive _ ((low[SQ]).p (low[SQ]).bot)
    ((low[SQ]).isCompatible (low[SQ]).bot).parabolic
  have hK'I : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' := hK'.isIwasawaCompact
  obtain ⟨da, -, hsf, ⟨c₂, -, hchart⟩, hshell⟩ :=
    (low[SQ]).integral_parabolicQuotient_eq_shellCoordinates (L[SQ, SR, hle]) hK'I
  have := hsf
  -- the integrand on `M_Q(𝔸)¹`
  let fX : V T → normOneSubgroup F M[SQ] → ℂ := fun X w =>
    relativeTruncation hG hi D hK hρ SR Tp φ
        (map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g) *
      (ArthurRelative.gammaPrime hG hi ν D SR SQ
        (height hi hK hρ (map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g) - Tp)
          X : ℂ) *
      (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g))
  have hcont : Continuous (fun w : normOneSubgroup F M[SQ] =>
      map F M[SQ] G ι[SQ] (w : AdelicGroupPoints F M[SQ]) * g) :=
    ((map F M[SQ] G ι[SQ]).continuous.comp continuous_subtype_val).mul continuous_const
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφinv).2
  have hφR := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφinv).1
  have hψQ := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl hψinv).1
  have hfm : ∀ X, Measurable (fX X) := fun X =>
    (((measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφc.measurable hφU).comp
      hcont.measurable).mul
      ((measurable_gammaPrime_height hG hi D hK hρ hRQ hSQ Tp X).comp hcont.measurable)).mul
      (Complex.continuous_conj.measurable.comp (hψc.measurable.comp hcont.measurable))
  have hQim := rationalImage_familyParabolic hG hi hν hSQ
  have hRim := rationalImage_familyParabolic hG hi hν hSR
  have hfinv : ∀ X (r : Λ[SQ, SR, hle]) (w : normOneSubgroup F M[SQ]),
      fX X ((r : normOneSubgroup F M[SQ]) * w) = fX X w := by
    intro X r w
    have hR : map F M[SQ] G ι[SQ] ((r : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) ∈
        rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
      rw [← hRim]
      exact (𝓕).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle r.2
    have hΛΓ : Λ[SQ, SR, hle] ≤ rationalNormOneSubgroup F M[SQ] := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (mapNormOne_rationalNormOne F _ _ _ z).symm⟩
    have hQ : map F M[SQ] G ι[SQ] ((r : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) ∈
        rationalImage F (Standard.parabolicHom i ν (SQ : Set Roots)) := by
      obtain ⟨y, hy⟩ := hΛΓ r.2
      rw [← hQim, ← hy]
      exact (𝓕).map_levi_mem_rationalImage Q[SQ] y
    simp only [fX, Subgroup.coe_mul, map_mul, mul_assoc]
    rw [← mul_assoc (relativeTruncation hG hi D hK hρ SR Tp φ _),
      relativeTruncation_mul_gammaPrime_rationalParabolic_mul hG hi hν D hK hρ hRQ hSQ Tp X hφR _ hR,
      hψQ _ hQ, mul_assoc]
  have hsh := fun X => hshell (fX X) (hfm X) (hfinv X) (hint X)
  have : IsProbabilityMeasure (compactHaarProbability F M[SQ] K' hK'I.isCompact) :=
    compactHaarProbability_isProbabilityMeasure F M[SQ] K' hK'I.isCompact
  have hNc := AdelicSubgroupPoints.isClosed_adelicPoints_range F M[SQ]
    ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))
  have : LocallyCompactSpace (AdelicSubgroupPoints.adelicPoints F M[SQ]
      (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])))) :=
    hNc.locallyCompactSpace
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F M[SQ]
      (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle]))) :
        Set (AdelicGroupPoints F M[SQ])) := hNc
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F M[SQ]
      (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])))) :=
    (low[SQ]).compactSpace_radicalRationalQuotient (L[SQ, SR, hle])
  have : (AdelicSubgroupPoints.normalizedHaarMeasure F M[SQ]
      (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
        (low[SQ]).p (L[SQ, SR, hle])))).IsHaarMeasure :=
    AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure _
  have hre := fun X => StandardParabolicFamily.integral_eq_integral_shellReorder _ _ _ _ (hsh X).1
  -- the point `y(m, k) = ι(m) ι(k) g`
  let y : normOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle])) × K' → Points := fun q =>
    map F M[SQ] G ι[SQ] (map F ((low[SQ]).M (L[SQ, SR, hle])) M[SQ]
      ((low[SQ]).l (L[SQ, SR, hle]) ≫ (low[SQ]).p (L[SQ, SR, hle])) q.1.val) *
      (map F M[SQ] G ι[SQ] q.2.val * g)
  let w : normOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle])) × K' → V T → ℂ := fun q X =>
    ((c₂ : ℝ) : ℂ) * ∫ x : (SQ \ SR : Finset Roots) → ℝ,
      ((((low[SQ]).relativeSplitCoordinateDensity (L[SQ, SR, hle])
        (Equiv.piCongrLeft (fun _ => ℝ) (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle)
          x)).toReal : ℝ) : ℂ) *
      (relativeTruncation hG hi D hK hρ SR Tp φ
          (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
            ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
              (Equiv.piCongrLeft (fun _ => ℝ)
                (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y q) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK hρ (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
            ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
              (Equiv.piCongrLeft (fun _ => ℝ)
                (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y q) - Tp) X : ℂ) *
        (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ
          (map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
            ((low[SQ]).relativeSplitAdelicPoint (L[SQ, SR, hle])
              (Equiv.piCongrLeft (fun _ => ℝ)
                (intrinsicRelativeSimpleRootsEquiv hG hi hν hSQ hle) x)) * y q)))
  have hw : ∀ q, w q ∈ Langlands.Analysis.polyExpSpace
      (gammaTermExponents ν hG hi hν D SR SQ lam lam')
      (k * k' * (2 ^ Fintype.card (SQ \ SR : Finset Roots) * (n + n + 1))) := by
    intro q
    have h0 := splitIntegral_mem_polyExpSpace hG hi hν D hK hρ hSQ hRQ hle hKs Tp hφc hφinv hf hf'
      hdec hdec' (y q)
    convert Submodule.smul_mem _ (((c₂ : ℝ) : ℂ)) h0 using 1
  have hiter : ∀ (X : V T) (q : normOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle])) × K'),
      ∫ b, ∫ nn, fX X ((low[SQ]).shellGroupCoordinates (L[SQ, SR, hle]) hK'I
          ((nn, (b, q.1)), q.2))
        ∂((AdelicSubgroupPoints.normalizedHaarMeasure F M[SQ]
          (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
            (low[SQ]).p (L[SQ, SR, hle])))).restrict
          (LeftCosetSpace.fundamentalDomain
            (AdelicSubgroupPoints.rationalSubgroup F M[SQ]
              (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
                (low[SQ]).p (L[SQ, SR, hle]))))
            (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F M[SQ]
              (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
                (low[SQ]).p (L[SQ, SR, hle]))))))
        ∂(da.withDensity (ParabolicIwasawaMeasure.relativePositiveDensity
          ((low[SQ]).p (L[SQ, SR, hle])) ((low[SQ]).l (L[SQ, SR, hle]))
          ((low[SQ]).a (L[SQ, SR, hle])))) = w q X := by
    intro X q
    rw [integral_congr_ae (Filter.Eventually.of_forall fun b =>
      integral_shellRadical_gammaTerm hG hi hν D hK hρ hSQ hRQ hle Tp X hφc hφinv hψc hψinv g
        hK'I b q.1 q.2)]
    exact integral_shellSplit_eq hG hi hν D hK hρ hSQ hle Tp X φ ψ (y q) da hchart
  have hae : ∀ X : V T, ∀ᵐ q ∂(((Measure.haar : Measure (normOneSubgroup F
        ((low[SQ]).M (L[SQ, SR, hle])))).restrict (LeftCosetSpace.fundamentalDomain
          (rationalNormOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle])))
          (isDiscrete_rationalNormOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle]))))).prod
        (compactHaarProbability F M[SQ] K' hK'I.isCompact)),
      ∫ p, fX X ((low[SQ]).shellGroupCoordinates (L[SQ, SR, hle]) hK'I ((p.2, (p.1, q.1)), q.2))
        ∂((da.withDensity (ParabolicIwasawaMeasure.relativePositiveDensity
          ((low[SQ]).p (L[SQ, SR, hle])) ((low[SQ]).l (L[SQ, SR, hle]))
          ((low[SQ]).a (L[SQ, SR, hle])))).prod
          ((AdelicSubgroupPoints.normalizedHaarMeasure F M[SQ]
            (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
              (low[SQ]).p (L[SQ, SR, hle])))).restrict
            (LeftCosetSpace.fundamentalDomain
              (AdelicSubgroupPoints.rationalSubgroup F M[SQ]
                (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
                  (low[SQ]).p (L[SQ, SR, hle]))))
              (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F M[SQ]
                (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, hle]) ≫
                  (low[SQ]).p (L[SQ, SR, hle]))))))) = w q X := by
    intro X
    filter_upwards [(hre X).1.prod_right_ae] with q hq
    rw [integral_prod _ hq]
    exact hiter X q
  have hwint : ∀ X : V T, Integrable (fun q => w q X) (((Measure.haar : Measure (normOneSubgroup F
        ((low[SQ]).M (L[SQ, SR, hle])))).restrict (LeftCosetSpace.fundamentalDomain
          (rationalNormOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle])))
          (isDiscrete_rationalNormOneSubgroup F ((low[SQ]).M (L[SQ, SR, hle]))))).prod
        (compactHaarProbability F M[SQ] K' hK'I.isCompact)) := fun X =>
    ((hre X).1.integral_prod_left).congr (hae X)
  have hFD := Langlands.Analysis.finiteDimensional_polyExpSpace
    (gammaTermExponents ν hG hi hν D SR SQ lam lam')
    (k * k' * (2 ^ Fintype.card (SQ \ SR : Finset Roots) * (n + n + 1)))
  have hmem := Langlands.Archimedean.InductionStages.integral_mem _ _ hw hwint
  convert hmem using 1
  funext X
  exact (hsh X).2.trans ((hre X).2.trans (integral_congr_ae (hae X)))

end Langlands.Global.ArthurTruncation
