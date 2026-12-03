import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableStatement
import Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay
import Langlands.Global.AdelicParabolicChartTorus
import Langlands.Global.AdelicParabolicQuotientSiegelBound
import Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates
import Langlands.Global.AdelicRelativeTruncationGammaTermConeFit
import Langlands.Global.ArthurTruncationGammaExpansion
import Langlands.Global.AdelicTwistedPairingIntegrand
import Langlands.Global.AdelicTwistedPairingSplitIntegral
import Langlands.Global.AdelicTwistedPairingCone
import Langlands.Global.AdelicLocalFinitenessBoundaryLogBounds
import Langlands.Global.AdelicNestedProjectedCoroots
import Langlands.Global.AdelicIwasawaProof

/-! # Integrability of the unfolded Levi pairing of a `Γ'` term, from rapid decay

For standard parabolic subgroups `R ⊆ Q`, automorphic forms `φ`, `ψ ∈ 𝒜_Q`, `g ∈ G(𝔸)` and a
sufficiently regular truncation parameter `T`, the function
`m ↦ Λ^{T,R} φ(m g) Γ'^Q_R(H_0(m g) − T, X) conj(ψ(m g))`
is integrable on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`. It is the form-pairing integrand associated with the
trace-kernel substitution of Arthur 1981, §2, pp. 16–17. The theorem
`ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay` bounds it in Siegel
coordinates for `R ∩ M_Q` using bounded relative support, `RelativeTruncationRapidDecayStatement`
and moderate growth. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

/-- Two real cocharacters of a split torus that have the same values on all characters are equal. -/
theorem eq_of_forall_eval_eq {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) {v w : V T}
    (h : ∀ α : characterLattice T, eval T α v = eval T α w) : v = w := by
  apply (isPerfPair_of_isSplitTorus hT).bijective_right.injective
  apply LinearMap.ext
  intro ξ
  change pair T ξ v = pair T ξ w
  induction ξ using TensorProduct.inductionOn with
  | tmul s α =>
    rw [show s ⊗ₜ[ℤ] α = s • ((1 : ℝ) ⊗ₜ[ℤ] α) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, ← eval_eq_pair, h]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]

namespace StandardParabolicFamily

open AdelicGroupPoints PositiveRealTorus ArthurTruncation AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

omit [NumberField F] in
/-- **Relative split coordinates are bounded by the roots outside the Levi.** There is `C ≥ 0`
such that `∑_α |y_α| ≤ C M` whenever the simple roots outside `Δ_0^P` are bounded by `M` in
absolute value on the relative split vector `∑_α y_α α̌_P`. Each coordinate `y_α` is the weight
`ϖ_α` of the vector, and `ϖ_α` is a combination of simple roots with nonnegative coefficients; the
simple roots of `Δ_0^P` vanish on the vector. -/
theorem exists_sum_abs_le_of_relativeSplitVector :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : fam.relativeSimpleRoots J → ℝ) (M : ℝ), 0 ≤ M →
      (∀ β ∈ simpleRelativeRoots fam.i fam.ν, β ∉ J.val →
        |eval fam.T β (fam.relativeSplitVector J y)| ≤ M) →
      ∑ α, |y α| ≤ C * M := by
  classical
  have : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  have hΘ : ((simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
      Finset (characterLattice fam.T)) : Set (characterLattice fam.T)) ⊆
      simpleRelativeRoots fam.i fam.ν := fun _ h => (mem_simpleFinset _ _).mp h
  have hw : ∀ α : fam.relativeSimpleRoots J,
      ∃ (c : RelativeRoot.indivisibleRoots fam.i → ℝ)
        (s : Finset (RelativeRoot.indivisibleRoots fam.i)),
        (∀ k ∈ s, (k : characterLattice fam.T) ∈ simpleRelativeRoots fam.i fam.ν) ∧
        (∀ k, 0 ≤ c k) ∧
        ∀ Y : V fam.T, fam.weightCoordinate J Y α =
          ∑ k ∈ s, c k * eval fam.T (k : characterLattice fam.T) Y := by
    intro α
    have hα : (α : characterLattice fam.T) ∈ ((simpleFinset fam.ν fam.connectedReductive
        fam.maximalSplit : Finset (characterLattice fam.T)) : Set (characterLattice fam.T)) :=
      (Finset.mem_filter.mp α.property).1
    obtain ⟨c, s, hs, hc, -, hsum⟩ := ArthurRelative.exists_weight_eq_sum_eval
      fam.connectedReductive fam.maximalSplit fam.coroots fam.generic hΘ hα
    exact ⟨c, s, fun k hk => hΘ (hs k hk), hc, fun Y => hsum Y⟩
  choose c s hs hc hsum using hw
  refine ⟨∑ α, ∑ k ∈ s α, c α k,
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun k _ => hc α k, ?_⟩
  intro y M hM hb
  have hk : ∀ α, ∀ k ∈ s α,
      |eval fam.T (k : characterLattice fam.T) (fam.relativeSplitVector J y)| ≤ M := by
    intro α k hk
    by_cases hkJ : (k : characterLattice fam.T) ∈ J.val
    · rw [fam.eval_relativeSplitVector J hkJ, abs_zero]
      exact hM
    · exact hb _ (hs α k hk) hkJ
  calc ∑ α, |y α|
      = ∑ α, |∑ k ∈ s α, c α k *
          eval fam.T (k : characterLattice fam.T) (fam.relativeSplitVector J y)| := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← hsum, fam.relativeSplitVector_weight J]
    _ ≤ ∑ α, ∑ k ∈ s α, c α k * M := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk' => ?_)
        rw [abs_mul, abs_of_nonneg (hc α k)]
        exact mul_le_mul_of_nonneg_left (hk α k hk') (hc α k)
    _ = (∑ α, ∑ k ∈ s α, c α k) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => (Finset.sum_mul _ _ _).symm

section LeviTorus

variable [IsAffineHom (fam.M J).X.hom]
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (k : T₁ ⟶ fam.T)

/-- The logarithm of a simple root of the Levi at a point of its Siegel torus is bounded by the
size `σ(x) = 1 + ∑_β |log |β(x)||`. -/
private theorem abs_characterLog_le_siegelRootLogSize_of_mem_simpleRoots
    {β : characterLattice fam.T} (hβ : β ∈ simpleRelativeRoots (fam.torus J) fam.ν)
    (x : intrinsicSubgroup F T₁) :
    |characterLog F T₁.toGrp x.val (k ≫ β)| ≤ siegelRootLogSize (fam.torus J) fam.ν k x := by
  have hfin : (simpleRelativeRoots (fam.torus J) fam.ν).Finite := by
    rw [fam.simpleRelativeRoots_torus_eq J]
    exact (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset
      J.property
  have : Finite (simpleRelativeRoots (fam.torus J) fam.ν) := hfin.to_subtype
  have h := single_le_finsum (f := fun α : simpleRelativeRoots (fam.torus J) fam.ν =>
    |characterLog F T₁.toGrp x.val (k ≫ α.val)|) ⟨β, hβ⟩ (Set.toFinite _)
    (fun _ => abs_nonneg _)
  unfold siegelRootLogSize
  linarith

end LeviTorus

section Chart

variable (Q R : StandardIndex F G fam.i fam.ν) (hRQ : R ≤ Q)
  {K' : Subgroup (AdelicGroupPoints F (fam.M Q))}
  (hK' : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p (fam.intrinsicStandardFamily Q).bot)
    K')
  {Tm : CommGroupScheme (Spec (CommRingCat.of F))} (k : Tm ⟶ (fam.intrinsicStandardFamily Q).T)

private local instance chartLeviAffineHom : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

set_option quotPrecheck false in
local notation "lowq" => fam.intrinsicStandardFamily Q
set_option quotPrecheck false in
local notation "Lq" => fam.intrinsicStandardIndex Q R hRQ
set_option quotPrecheck false in
local notation "mG" => map F (fam.M Q) G (fam.l Q ≫ fam.p Q)
set_option quotPrecheck false in
local notation "mL" => map F ((lowq).M Lq) (fam.M Q) ((lowq).l Lq ≫ (lowq).p Lq)
set_option quotPrecheck false in
local notation "ppq" => positivePointMap F ((lowq).M Lq) ((lowq).A Lq) ((lowq).a Lq)
set_option quotPrecheck false in
local notation "Bq" => relativePositiveSubgroup ((lowq).l Lq ≫ (lowq).p Lq) ((lowq).a Lq)
set_option quotPrecheck false in
local notation "Nq" => AdelicSubgroupPoints.adelicPoints F (fam.M Q)
  (SubgroupFunctor.range ((lowq).iU Lq ≫ (lowq).p Lq))
set_option quotPrecheck false in
local notation "eBq" => (lowq).relativeSplitCoordinatesEquiv Lq
set_option quotPrecheck false in
local notation "bMq" => positiveMap F ((lowq).M Lq) (lowq).T ((lowq).torus Lq) Tm k

/-- **Chart points as translates of torus points.** For `n ∈ U_{R,Q}(𝔸)`, a point `b` of the
relative positive split component of `R ∩ M_Q`, a positive point `x` of the Siegel torus of its
Levi, `y` in that Levi and `κ ∈ M_Q(𝔸)`, the image in `G(𝔸)` of `n b x y κ`, translated by `g`,
is `n a c` with `a` a point of the maximal split torus and `c = y κ g`; the height `H_0` of `a`
in `M_Q` is `H_R(b) + H_0(x)`. -/
theorem exists_chart_eq_torus (n : Nq) (b : Bq) (x : intrinsicSubgroup F Tm)
    (y : AdelicGroupPoints F ((lowq).M Lq)) (κ : AdelicGroupPoints F (fam.M Q))
    (g : AdelicGroupPoints F G) :
    ∃ a : intrinsicSubgroup F fam.T,
      mG ((n : AdelicGroupPoints F (fam.M Q)) * (mL (ppq b.val) * mL (bMq x * y)) * κ) * g =
        mG (n : AdelicGroupPoints F (fam.M Q)) *
          (map F fam.T.toGrp G fam.i a.val * (mG (mL y * κ) * g)) ∧
      (lowq).minimalHeight hK' (map F (lowq).T.toGrp (fam.M Q) (lowq).i a.val) =
        (lowq).relativeSplitVector Lq (eBq b) + (lowq).minimalHeight hK' (mL (bMq x)) := by
  obtain ⟨a, ha, hH⟩ := (lowq).exists_chartTorusPoint Lq hK' k b x
  refine ⟨a, ?_, hH⟩
  have hι : mG (map F (lowq).T.toGrp (fam.M Q) (lowq).i a.val) =
      map F fam.T.toGrp G fam.i a.val := by
    rw [← map_comp_apply_of_hom]
    exact congrArg (fun f => map F fam.T.toGrp G f a.val) (fam.torus_comp Q)
  rw [map_mul mL, ← mul_assoc (mL (ppq b.val)), ha]
  simp only [map_mul, hι, mul_assoc]

end Chart

end StandardParabolicFamily

namespace ArthurTruncation

open AdelicGroupPoints PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors
  RepresentationGrowth Langlands.LinearAlgebra.RationalSpan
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

omit [Mono i.hom.hom.left] in
/-- The height `H_0` of a positive torus point of `G` is the minimal height, in the Levi `M_Q`,
of the same torus point: both are the logarithm of the torus point. -/
theorem height_positiveTorusMap_eq_intrinsic [IsAffine G.X.left] (SQ : Finset Roots)
    {K' : Subgroup (AdelicGroupPoints F M[SQ])}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K') (a : intrinsicSubgroup F T) :
    height hi hK hρ (positiveTorusMap F i a) =
      (low[SQ]).minimalHeight hK' (map F (low[SQ]).T.toGrp M[SQ] (low[SQ]).i a.val) := by
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  apply eq_of_forall_eval_eq hi.isSplitSubtorus.1
  intro α
  rw [positiveTorusMap_apply, eval_height_torus]
  unfold StandardParabolicFamily.minimalHeight
  exact (eval_height_torus (low[SQ]).maximalSplit ((low[SQ]).isIwasawaCompact_standardBot hK')
    (low[SQ]).bijective_restrictToTorus_bot α a.val).symm

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- `|Γ'^P_R(H, X)| ≤ 1`: by the product formula, `Γ'` is a product of differences of two
indicators. -/
theorem abs_gammaPrime_le_one {SR SP : Finset Roots} (hRP : SR ⊆ SP) (hSP : (SP : Set Roots) ⊆ Δ)
    (H X : V T) : |ArthurRelative.gammaPrime hG hi ν D SR SP H X| ≤ 1 := by
  rw [ArthurRelative.gammaPrime_eq_prod hG hi D hRP hSP, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun α _ => ?_
  split_ifs <;> norm_num

set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h
set_option quotPrecheck false in
local notation "ML[" SQ "," SR "," h "]" =>
  (low[SQ]).M ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h)
set_option quotPrecheck false in
local notation "mL[" SQ "," SR "," h "]" =>
  map F ((low[SQ]).M (L[SQ, SR, h])) M[SQ]
    ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "pp[" SQ "," SR "," h "]" =>
  positivePointMap F ((low[SQ]).M (L[SQ, SR, h])) ((low[SQ]).A (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "B[" SQ "," SR "," h "]" =>
  relativePositiveSubgroup ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "N[" SQ "," SR "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F M[SQ]
    (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h])))
set_option quotPrecheck false in
local notation "bM[" SQ "," SR "," h "," k "]" =>
  positiveMap F ((low[SQ]).M (L[SQ, SR, h])) (low[SQ]).T ((low[SQ]).torus (L[SQ, SR, h])) _ k

set_option maxHeartbeats 1600000 in
/-- **The `Γ'` integrand on the chart of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.** Let `f` be left invariant
under `N_R(𝔸)` with the bounds at translates of positive torus points of
`exists_norm_relativeTruncation_positiveTorusMap_mul_le`, and let `ψ` have moderate growth. For
compact sets `Ω_N ⊆ U_{R,Q}(𝔸)` and `Ω_M ⊆ M_R(𝔸)`, a chamber threshold `t` and a power `d` there
are `R_b` and `E ≥ 0` such that at `z = ι(n b x y κ) g`, for `n ∈ Ω_N`, `b` in the relative positive
split component of `R ∩ M_Q`, `x` in the chamber of the Siegel torus of `M_R`, `y ∈ Ω_M` and
`κ ∈ K'`,
`|f(z) Γ'^Q_R(H_0(z) − T, X) conj ψ(z)| ≤ [∑_α |y_α(b)| ≤ R_b] E δ(x) σ(x)^{-d}`,
where `y_α(b)` are the relative split coordinates of `b`, `δ` is the modulus of the Siegel torus
of `M_R` and `σ(x) = 1 + ∑_β |log |β(x)||`. -/
theorem exists_gammaTerm_chart_bound [IsAffine G.X.left] {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    {K' : Subgroup (AdelicGroupPoints F M[SQ])}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K')
    {Tm : CommGroupScheme (Spec (CommRingCat.of F))} (k : Tm ⟶ (low[SQ]).T)
    (hsetupM : IsSiegelAlgebraicSetup F (ML[SQ, SR, hle]) (low[SQ]).T
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν Tm k)
    (Tp X : V T) (g : Points) {f ψ : Points → ℂ}
    (hfu : ∀ (u : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR]))) (z : Points),
      f ((u : Points) * z) = f z)
    (hdec : ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
      ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖f (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {Cψ r₀ : ℝ} (hψ : ∀ x, ‖ψ x‖ ≤ Cψ * adelicSourceNorm F G rho x ^ r₀)
    (ΩN : Set (N[SQ, SR, hle])) (hΩN : IsCompact ΩN) (t : ℝ≥0ˣ)
    (ΩM : Set (AdelicGroupPoints F (ML[SQ, SR, hle]))) (hΩM : IsCompact ΩM) (dM : ℕ) :
    ∃ Rb E : ℝ, 0 ≤ E ∧ ∀ n ∈ ΩN, ∀ b : B[SQ, SR, hle],
      ∀ x ∈ weakSimpleRootChamber F Tm (low[SQ]).T k (ML[SQ, SR, hle])
        ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t,
      ∀ y ∈ ΩM, ∀ κ ∈ K',
        ‖f (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
              (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
                mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g) *
          (ArthurRelative.gammaPrime hG hi ν D SR SQ
            (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
              (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
                mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g) - Tp) X : ℂ) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
              (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
                mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g))‖ ≤
        (if ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| ≤ Rb then E
          else 0) *
          ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν) (j := k) x :
            ℝ≥0) : ℝ) *
          (siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x)⁻¹ ^ dM := by
  classical
  have hKs : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr fun β hβ => hKs (hRQ hβ)
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  -- a finite set of characters spanning `X(T) ⊗ ℚ`
  obtain ⟨Zχ, hZ, -, hspan⟩ := exists_finite_ambient_characters_span F i ν hG hi hν
  let SΔ : Finset Roots := simpleFinset ν hG hi
  let S : Finset Roots := SΔ ∪ hZ.toFinset
  have hS : ratSpan (S : Set Roots) = ⊤ := by
    have hSe : (S : Set Roots) = Δ ∪ Zχ := by
      ext χ
      simp only [S, SΔ, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union, Finset.mem_coe,
        mem_simpleFinset hG hi]
    rw [hSe]
    exact hspan
  -- the compact sets
  let cMap : AdelicGroupPoints F (ML[SQ, SR, hle]) × AdelicGroupPoints F M[SQ] → Points :=
    fun q => map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] q.1 * q.2) * g
  have hcMap : Continuous cMap :=
    ((map F M[SQ] G ι[SQ]).continuous.comp
      (((mL[SQ, SR, hle]).continuous.comp continuous_fst).mul continuous_snd)).mul continuous_const
  let Ω : Set Points := cMap '' (ΩM ×ˢ (K' : Set (AdelicGroupPoints F M[SQ])))
  have hΩ : IsCompact Ω := (hΩM.prod hK'.isCompact).image hcMap
  let Ω₁ : Set Points :=
    (fun n : N[SQ, SR, hle] => map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ])) '' ΩN
  have hΩ₁ : IsCompact Ω₁ :=
    hΩN.image ((map F M[SQ] G ι[SQ]).continuous.comp continuous_subtype_val)
  -- the decay of `f` and the growth of `ψ`
  obtain ⟨r, hr, hdecr⟩ := hdec Ω hΩ (Real.log ((t : ℝ≥0) : ℝ)) S hS
  obtain ⟨Bψ, rψ, hBψ, hrψ, hψb⟩ :=
    exists_norm_mul_positiveTorusMap_mul_le_of_moderateGrowth hi hK hρ rho ψ hψ Ω₁ Ω hΩ₁ hΩ S hS
  -- the support of `Γ'`
  obtain ⟨CΓ, hCΓ, hΓsupp⟩ :=
    ArthurRelative.exists_abs_eval_le_of_gammaPrime_ne_zero hG hi hν D hRQ hKs
  set MX := ∑ β ∈ SQ \ SR, |ArthurRelative.weight hG hi ν D (SQ : Set Roots) β X| with hMX
  have hMX0 : 0 ≤ MX := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcont : Continuous fun c : Points => ∑ α ∈ SQ \ SR,
      |eval T α (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c - Tp))| := by
    refine continuous_finsetSum _ fun α _ => ?_
    have h := continuous_linear_height hi hK hρ
      ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
    have h2 : Continuous fun c : Points =>
        |((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
            (height hi hK hρ c) -
          ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots))) Tp| :=
      (h.sub continuous_const).abs
    refine h2.congr fun c => ?_
    simp only [LinearMap.comp_apply, map_sub]
  obtain ⟨Mc, hMc⟩ := hΩ.exists_bound_of_continuousOn hcont.continuousOn
  -- the relative split coordinates
  obtain ⟨Cy, hCy, hCyb⟩ :=
    (low[SQ]).exists_sum_abs_le_of_relativeSplitVector (L[SQ, SR, hle])
  set M₀ := CΓ * MX + max Mc 0 with hM₀
  have hM₀0 : 0 ≤ M₀ := add_nonneg (mul_nonneg hCΓ hMX0) (le_max_right _ _)
  set Rb := Cy * M₀ with hRb
  have hRb0 : 0 ≤ Rb := mul_nonneg hCy hM₀0
  -- the characters of `S` on the two components of the height
  have hχ : ∀ χ : Roots, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ y, |eval T χ ((low[SQ]).relativeSplitVector (L[SQ, SR, hle]) y)| ≤ C₁ * ∑ α, |y α|) ∧
      (∀ v ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ (L[SQ, SR, hle]).val, |eval T β v| ≤ R) → |eval T χ v| ≤ C₂ * R) := fun χ => by
    obtain ⟨C₁, h1, h1'⟩ := (low[SQ]).exists_abs_relativeSplitVector_le (L[SQ, SR, hle]) (eval T χ)
    obtain ⟨C₂, h2, h2'⟩ :=
      (low[SQ]).exists_abs_le_of_mem_corootSubspace (L[SQ, SR, hle]) (eval T χ)
    exact ⟨C₁, C₂, h1, h2, h1', h2'⟩
  choose C₁ C₂ hC₁ hC₂ hC₁b hC₂b using hχ
  set D₁ := ∑ χ ∈ S, C₁ χ with hD₁
  set D₂ := ∑ χ ∈ S, C₂ χ with hD₂
  have hD₁0 : 0 ≤ D₁ := Finset.sum_nonneg fun χ _ => hC₁ χ
  have hD₂0 : 0 ≤ D₂ := Finset.sum_nonneg fun χ _ => hC₂ χ
  -- the decay on the chamber of the Levi
  obtain ⟨nn, Cn, hCn, hchamber⟩ :=
    (low[SQ]).exists_leviChamber_exp_le (L[SQ, SR, hle]) k hSRL t ((r + rψ) * D₂) dM
  obtain ⟨B, hB⟩ := hdecr nn
  have hE1 : 0 ≤ |B| * Bψ * Real.exp ((r + rψ) * (D₁ * Rb)) :=
    mul_nonneg (mul_nonneg (abs_nonneg B) hBψ) (Real.exp_pos _).le
  have hE0 : 0 ≤ |B| * Bψ * Real.exp ((r + rψ) * (D₁ * Rb)) * Cn := mul_nonneg hE1 hCn
  refine ⟨Rb, |B| * Bψ * Real.exp ((r + rψ) * (D₁ * Rb)) * Cn, hE0, ?_⟩
  intro n hn b x hx y hy κ hκ
  have hσ := one_le_siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x
  have hRHS : 0 ≤ ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν)
      (j := k) x : ℝ≥0) : ℝ) *
      (siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x)⁻¹ ^ dM :=
    mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
  -- the chart point
  obtain ⟨a, hz, hH⟩ := (𝓕).exists_chart_eq_torus Q[SQ] Q[SR] hle hK' k n b x y κ g
  set c := map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] y * κ) * g with hc
  have hcΩ : c ∈ Ω := ⟨(y, κ), ⟨hy, hκ⟩, rfl⟩
  let u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR])) :=
    ⟨_, (𝓕).map_intrinsicRadical_mem hle n⟩
  have hu₁ : (u : Points) ∈ Ω₁ := ⟨n, hn, rfl⟩
  set z := map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
      (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) * mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) *
      κ) * g with hzdef
  have hzA : z = (u : Points) * (positiveTorusMap F i a * c) :=
    hz.trans (congrArg (fun w => (u : Points) * (w * c))
      (positiveTorusMap_apply (F := F) (i := i) a).symm)
  -- heights
  set vb : V T := (low[SQ]).relativeSplitVector (L[SQ, SR, hle])
    ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) with hvb
  set vx : V T := (low[SQ]).minimalHeight hK' (mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x)) with hvx
  have hHA : height hi hK hρ (positiveTorusMap F i a) = vb + vx :=
    (height_positiveTorusMap_eq_intrinsic hG hi hν hK hρ SQ hK' a).trans hH
  have hHz : height hi hK hρ z = vb + vx + height hi hK hρ c := by
    rw [hzA, height_familyRadical_mul hG hi hν hK hρ u, height_positiveTorusMap_mul hi hK hρ a c,
      hHA]
  have hvxmem : vx ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val :=
    (low[SQ]).minimalHeight_positiveMap_mem (L[SQ, SR, hle]) hK' k hsetupM x
  have hvxβ : ∀ β, eval T β vx = characterLog F Tm.toGrp x.val (k ≫ β) := fun β =>
    (low[SQ]).eval_minimalHeight_positiveMap (L[SQ, SR, hle]) hK' k x β
  have hvbβ : ∀ β ∈ (L[SQ, SR, hle]).val, eval T β vb = 0 := fun β hβ =>
    (low[SQ]).eval_relativeSplitVector (L[SQ, SR, hle]) hβ _
  have hβtorus : ∀ β ∈ (L[SQ, SR, hle]).val,
      β ∈ simpleRelativeRoots ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν := fun β hβ => by
    rw [(low[SQ]).simpleRelativeRoots_torus_eq (L[SQ, SR, hle])]
    exact hβ
  have hvxσ : ∀ β ∈ (L[SQ, SR, hle]).val, |eval T β vx| ≤
      siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x := fun β hβ => by
    rw [hvxβ β]
    exact (low[SQ]).abs_characterLog_le_siegelRootLogSize_of_mem_simpleRoots (L[SQ, SR, hle]) k
      (hβtorus β hβ) x
  -- the level projection of the height
  have hc' : (low[SQ]).i ≫ ι[SQ] = i := (𝓕).torus_comp Q[SQ]
  have hnest := @nestedProjectedCoroots F _ G M[SQ] _ _ T i
    (low[SQ]).i _ (low[SQ]).maximalSplit.isSplitSubtorus.mono hG hi (low[SQ]).connectedReductive
    (low[SQ]).maximalSplit ι[SQ] ν D (low[SQ]).coroots hc' hν
    (low[SQ]).generic (L[SQ, SR, hle]).val (Q[SR]).property (L[SQ, SR, hle]).property
  have hπb : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) vb = vb := by
    rw [← hI, ← hnest.1]
    exact (low[SQ]).levelProjection_relativeSplitVector (L[SQ, SR, hle]) _
  have hπx : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) vx = 0 := by
    rw [← hI, ← hnest.1]
    exact (low[SQ]).levelProjection_eq_zero_of_mem_corootSubspace (L[SQ, SR, hle]) hvxmem
  have hπz : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ z - Tp) = vb + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c - Tp) := by
    rw [hHz, show vb + vx + height hi hK hρ c - Tp = vb + vx + (height hi hK hρ c - Tp) by abel,
      map_add, map_add, hπb, hπx, add_zero]
  -- the case `Γ' = 0`
  by_cases hΓ : ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ z - Tp) X = 0
  · rw [hΓ, Int.cast_zero, mul_zero, zero_mul, norm_zero]
    split_ifs
    · rw [mul_assoc]
      exact mul_nonneg hE0 hRHS
    · simp
  -- the support of `Γ'` bounds the relative split coordinates
  have hsupp := hΓsupp _ X hΓ
  have hroots := ((𝓕).intrinsicStandardRootData Q[SQ]).2.2.1
  have hyb : ∀ β ∈ simpleRelativeRoots (low[SQ]).i (low[SQ]).ν, β ∉ (L[SQ, SR, hle]).val →
      |eval T β vb| ≤ M₀ := by
    intro β hβ hβL
    have h1 : β ∈ ((Q[SQ]).val : Set Roots) := (Set.ext_iff.mp hroots β).mp hβ
    have hβSQ : β ∈ SQ := h1.1
    have hβSR : β ∉ SR := fun h => hβL ((hSRL β).mp h)
    have hmem : β ∈ SQ \ SR := Finset.mem_sdiff.mpr ⟨hβSQ, hβSR⟩
    have h2 := hsupp β hmem
    rw [hπz, map_add] at h2
    have h3 : |eval T β (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c - Tp))| ≤ max Mc 0 := by
      have h4 := hMc c hcΩ
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h4
      exact (Finset.single_le_sum (f := fun α => |eval T α (ArthurRelative.levelProjection hG hi
        ν D (SR : Set Roots) (height hi hK hρ c - Tp))|) (fun _ _ => abs_nonneg _) hmem).trans
        (h4.trans (le_max_left _ _))
    obtain ⟨h2a, h2b⟩ := abs_le.mp h2
    obtain ⟨h3a, h3b⟩ := abs_le.mp h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| ≤ Rb :=
    hCyb _ M₀ hM₀0 hyb
  rw [ite_eq_left hsum]
  -- the bounds of the characters of `S`
  set σx := siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x with hσx
  set Rx := D₁ * Rb + D₂ * σx with hRx
  have hRx0 : 0 ≤ Rx := add_nonneg (mul_nonneg hD₁0 hRb0) (mul_nonneg hD₂0 (by linarith))
  have hSbound : ∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ Rx := by
    intro χ hχS
    rw [hHA, map_add]
    have h1 := (hC₁b χ _).trans (mul_le_mul_of_nonneg_left hsum (hC₁ χ))
    have h2 := hC₂b χ vx hvxmem σx (by linarith) hvxσ
    have h1' : C₁ χ ≤ D₁ := Finset.single_le_sum (fun χ _ => hC₁ χ) hχS
    have h2' : C₂ χ ≤ D₂ := Finset.single_le_sum (fun χ _ => hC₂ χ) hχS
    calc |eval T χ vb + eval T χ vx| ≤ |eval T χ vb| + |eval T χ vx| := abs_add_le _ _
      _ ≤ C₁ χ * Rb + C₂ χ * σx := add_le_add h1 h2
      _ ≤ D₁ * Rb + D₂ * σx := add_le_add (mul_le_mul_of_nonneg_right h1' hRb0)
          (mul_le_mul_of_nonneg_right h2' (by linarith))
  have hlogβ : ∀ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a)) =
      characterLog F Tm.toGrp x.val (k ≫ β) := by
    intro β hβ
    rw [hHA, map_add, hvbβ β ((hSRL β).mp hβ), zero_add, hvxβ β]
  have hτ : ∀ β ∈ SR, Real.log ((t : ℝ≥0) : ℝ) ≤
      eval T β (height hi hK hρ (positiveTorusMap F i a)) := by
    intro β hβ
    rw [hlogβ β hβ]
    exact (mem_weakSimpleRootChamber_iff_log F Tm (low[SQ]).T k (ML[SQ, SR, hle])
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t x).mp hx β (hβtorus β ((hSRL β).mp hβ))
  have hsumβ : ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a)) =
      ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β) :=
    Finset.sum_congr rfl hlogβ
  -- the three factors
  have hf1 : ‖f z‖ ≤ |B| * Real.exp (r * Rx) *
      Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
    rw [hzA, hfu u, ← hsumβ]
    exact (hB a Rx hRx0 hSbound hτ c hcΩ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hf2 : ‖(ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ z - Tp) X : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_gammaPrime_le_one hG hi D hRQ hKs _ X
  have hf3 : ‖(starRingEnd ℂ) (ψ z)‖ ≤ Bψ * Real.exp (rψ * Rx) := by
    rw [RCLike.norm_conj, hzA]
    exact hψb _ hu₁ a Rx hRx0 hSbound c hcΩ
  have hcham := hchamber x hx
  have hexp : Real.exp (r * Rx) *
      Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) *
      Real.exp (rψ * Rx) = Real.exp ((r + rψ) * (D₁ * Rb)) *
      Real.exp ((r + rψ) * D₂ * σx - nn * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hRx]
    ring
  calc ‖f z * (ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ z - Tp) X : ℂ) *
        (starRingEnd ℂ) (ψ z)‖
      = ‖f z‖ * ‖(ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ z - Tp) X : ℂ)‖ *
          ‖(starRingEnd ℂ) (ψ z)‖ := by rw [norm_mul, norm_mul]
    _ ≤ (|B| * Real.exp (r * Rx) *
          Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β))) * 1 *
          (Bψ * Real.exp (rψ * Rx)) := by
        have hX1 : 0 ≤ |B| * Real.exp (r * Rx) *
            Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
          positivity
        exact mul_le_mul (mul_le_mul hf1 hf2 (norm_nonneg _) hX1) hf3 (norm_nonneg _)
          (mul_nonneg hX1 zero_le_one)
    _ = |B| * Bψ * Real.exp ((r + rψ) * (D₁ * Rb)) *
          Real.exp ((r + rψ) * D₂ * σx - nn * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
        rw [mul_assoc (|B| * Bψ), ← hexp]
        ring
    _ ≤ |B| * Bψ * Real.exp ((r + rψ) * (D₁ * Rb)) *
          (Cn * ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν)
            (j := k) x : ℝ≥0) : ℝ) * σx⁻¹ ^ dM) :=
        mul_le_mul_of_nonneg_left hcham hE1
    _ = |B| * Bψ * Real.exp ((r + rψ) * (D₁ * Rb)) * Cn *
          ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν)
            (j := k) x : ℝ≥0) : ℝ) * σx⁻¹ ^ dM := by ring

/-- The discrete quotient measure is homogeneous in the measure on the group. -/
private theorem discreteQuotientMeasure_nnreal_smul {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Γ₀ : Subgroup H} (hΓ : IsDiscrete (Γ₀ : Set H)) (c : ℝ≥0) (μ₀ : Measure H) :
    LeftCosetSpace.discreteQuotientMeasure Γ₀ hΓ (c • μ₀) =
      c • LeftCosetSpace.discreteQuotientMeasure Γ₀ hΓ μ₀ := by
  unfold LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
  rw [Measure.restrict_smul, Measure.map_smul]
  exact (LeftCosetSpace.measurable_mk Γ₀).aemeasurable

set_option maxHeartbeats 1600000 in
/-- **Integrability of the unfolded `Γ'` term from decay at torus translates.** Let `R ⊆ Q` be
standard parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ`, `ψ ∈ 𝒜_Q`, `g ∈ G(𝔸)`, `X ∈ 𝔞_0`
and `T` a truncation parameter for which every `φ' ∈ 𝒜_R` has the decay
`|Λ^{T,R} φ'(a c)| ≤ B e^{r R} e^{−n ∑_{β ∈ Δ_0^R} β(H_0(a))}` of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`). Then
`m ↦ Λ^{T,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T, X) conj(ψ(ι(m) g))` is integrable on
`(R ∩ M_Q)(F) \ M_Q(𝔸)¹` for the quotient of any Haar measure `μ_M` on `M_Q(𝔸)¹`.

Proof: `Λ^{T,R} φ = Λ^{T,R} φ_R` with `φ_R ∈ 𝒜_R`; the integral over the quotient is bounded by an
integral over the coordinates of a Siegel set of `M_Q` adapted to `R ∩ M_Q`
(`StandardParabolicFamily.exists_parabolicQuotient_lintegral_le`); on that chart the integrand is
bounded by `exists_gammaTerm_chart_bound`, with compact support in the split component
`A_R^Q`, so the remaining integral over `A_R^Q` is finite
(`StandardParabolicFamily.lintegral_relativePositive_lt_top`). -/
theorem integrable_gammaTerm_of_torusTranslateDecay [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (μM : Measure (normOneSubgroup F M[SQ])) [μM.IsHaarMeasure] (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ) (g : Points) (X : V T) :
    Integrable (fun x : LeftCosetSpace (parabolicRationalNormOneSubgroup
        ((low[SQ]).p (L[SQ, SR, hle]))) =>
      relativeTruncation hG hi D hK hρ SR Tp φ
          (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK hρ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) - Tp)
            X : ℂ) *
        (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g)))
      (LeftCosetSpace.discreteQuotientMeasure _
        (isDiscrete_parabolicRationalNormOneSubgroup _) μM) := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  obtain ⟨K', hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F M[SQ]
    (low[SQ]).connectedReductive _ ((low[SQ]).p (low[SQ]).bot)
    ((low[SQ]).isCompatible (low[SQ]).bot).parabolic
  have hK'I : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' := hK'.isIwasawaCompact
  -- Siegel coordinates of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`
  obtain ⟨Tm, k, hsetupM⟩ := (low[SQ]).exists_leviSiegelAlgebraicSetup (L[SQ, SR, hle])
  obtain ⟨ΩN, t, ΩM, dM, Lc, da, hΩN, hΩM, hLc, hda, -, hGEN⟩ :=
    (low[SQ]).exists_parabolicQuotient_lintegral_le (L[SQ, SR, hle]) hK'I k hsetupM
  -- the constant term along `R` and the bound on the chart
  have hφR := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle φ hφ
  have hΛ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hφc hφ.1
  have hdec := hLG _ hφR
  rw [hΛ] at hdec
  obtain ⟨Cψ, -, r₀, hψg⟩ := hψ.2.2.2.2
  have hfu := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφ.1
  obtain ⟨Rb, E, hE, hbound⟩ := exists_gammaTerm_chart_bound hG hi hν D hK hρ rho hSQ hRQ hle hK'I
    k hsetupM Tp X g hfu hdec hψg ΩN hΩN t ΩM hΩM dM
  -- the integrand on `M_Q(𝔸)`
  have hcont : Continuous (fun m : AdelicGroupPoints F M[SQ] => map F M[SQ] G ι[SQ] m * g) :=
    (map F M[SQ] G ι[SQ]).continuous.mul continuous_const
  let fM : AdelicGroupPoints F M[SQ] → ℂ := fun m =>
    relativeTruncation hG hi D hK hρ SR Tp φ (map F M[SQ] G ι[SQ] m * g) *
      (ArthurRelative.gammaPrime hG hi ν D SR SQ
        (height hi hK hρ (map F M[SQ] G ι[SQ] m * g) - Tp) X : ℂ) *
      (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] m * g))
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφ.1).2
  have hφRinv := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ.1).1
  have hψQ := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl hψ.1).1
  have hfm : Measurable fM :=
    (((measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφc.measurable hφU).comp
      hcont.measurable).mul
      ((measurable_gammaPrime_height hG hi D hK hρ hRQ hSQ Tp X).comp hcont.measurable)).mul
      (Complex.continuous_conj.measurable.comp (hψc.measurable.comp hcont.measurable))
  have hQim := rationalImage_familyParabolic hG hi hν hSQ
  have hRim := rationalImage_familyParabolic hG hi hν hSR
  have hR : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      map F M[SQ] G ι[SQ] g₀ ∈
        rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
    rintro _ ⟨z, rfl⟩
    rw [← hRim]
    change map F M[SQ] G ι[SQ] (map F ((low[SQ]).P (L[SQ, SR, hle])) M[SQ]
      ((low[SQ]).p (L[SQ, SR, hle])) (rational F ((low[SQ]).P (L[SQ, SR, hle])) z)) ∈ _
    rw [← map_comp_apply_of_hom]
    exact (𝓕).map_intrinsicParabolic_mem_rationalImage hle z
  have hQ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      map F M[SQ] G ι[SQ] g₀ ∈
        rationalImage F (Standard.parabolicHom i ν (SQ : Set Roots)) := by
    rintro _ ⟨z, rfl⟩
    rw [← hQim]
    change map F M[SQ] G ι[SQ] (map F ((low[SQ]).P (L[SQ, SR, hle])) M[SQ]
      ((low[SQ]).p (L[SQ, SR, hle])) (rational F ((low[SQ]).P (L[SQ, SR, hle])) z)) ∈ _
    rw [map_rational]
    exact (𝓕).map_levi_mem_rationalImage Q[SQ] _
  have hfinv : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      ∀ m : AdelicGroupPoints F M[SQ], fM (g₀ * m) = fM m := by
    intro g₀ hg₀ m
    simp only [fM, map_mul, mul_assoc]
    rw [← mul_assoc (relativeTruncation hG hi D hK hρ SR Tp φ _),
      relativeTruncation_mul_gammaPrime_rationalParabolic_mul hG hi hν D hK hρ hRQ hSQ Tp X hφRinv
        _ (hR g₀ hg₀), hψQ _ (hQ g₀ hg₀), mul_assoc]
  -- the bound in the split coordinates
  let dc : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ := fun α =>
    |(low[SQ]).relativeSplitDensityCoefficient (L[SQ, SR, hle]) α| + 1
  have hdc : ∀ α, dc α = |(low[SQ]).relativeSplitDensityCoefficient (L[SQ, SR, hle]) α| + 1 :=
    fun _ => rfl
  have hdc0 : ∀ α, 0 ≤ dc α := fun α => by
    rw [hdc]
    exact add_nonneg (abs_nonneg _) zero_le_one
  let Φ : B[SQ, SR, hle] → ℝ≥0∞ := fun b => ENNReal.ofReal
    (if ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| ≤ Rb then E else 0)
  have hΦ : ∀ b, Φ b ≤
      {x : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ | ∀ α, -Rb - 1 < x α}.indicator
        (fun x => ENNReal.ofReal (E * Real.exp (∑ α, dc α * Rb) *
          Real.exp (∑ α, (-dc α * x α + 0 * |x α|))))
        ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) := by
    intro b
    by_cases hb : ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| ≤ Rb
    · have hα : ∀ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| ≤ Rb :=
        fun α => (Finset.single_le_sum
          (f := fun α => |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ α)).trans hb
      have hmem : (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b ∈
          {x : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ | ∀ α, -Rb - 1 < x α} :=
        fun α => by
          have h1 := (abs_le.mp (hα α)).1
          linarith
      have hΦb : Φ b = ENNReal.ofReal E := by
        simp only [Φ, hb, ↓reduceIte]
      rw [Set.indicator_of_mem hmem, hΦb]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 0 ≤ ∑ α, dc α * Rb + ∑ α, (-dc α *
          (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α +
          0 * |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun α _ => ?_
        have h1 := (abs_le.mp (hα α)).2
        nlinarith [mul_nonneg (hdc0 α) (sub_nonneg.mpr h1)]
      calc E = E * 1 := (mul_one E).symm
        _ ≤ E * Real.exp (∑ α, dc α * Rb + ∑ α, (-dc α *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α +
              0 * |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|)) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp hexp) hE
        _ = _ := by rw [Real.exp_add, mul_assoc]
    · have hΦb : Φ b = 0 := by
        simp only [Φ, hb, ↓reduceIte, ENNReal.ofReal_zero]
      rw [hΦb]
      exact zero_le
  have hfin := (low[SQ]).lintegral_relativePositive_lt_top (L[SQ, SR, hle]) da hda Φ
    (fun α => -dc α) (fun _ => -Rb - 1) (fun _ => 0) (E * Real.exp (∑ α, dc α * Rb))
    (fun _ => le_rfl) (fun α => by rw [hdc]; linarith) hΦ
  -- finiteness on the quotient
  have hfinM : ∫⁻ q : LeftCosetSpace (parabolicRationalNormOneSubgroup
        ((low[SQ]).p (L[SQ, SR, hle]))),
      ‖fM ((q.out : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ])‖ₑ
      ∂LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _) <
        ∞ := by
    refine (hGEN (fun m => ‖fM m‖ₑ) hfm.enorm
      (fun g₀ hg₀ x => by simp only [hfinv g₀ hg₀ x]) Φ ?_).trans_lt ?_
    · intro n hn b x hx y hy κ hκ
      have hreal := hbound n hn b x hx y hy κ hκ
      have h1 : 0 ≤ (if ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| ≤ Rb
          then E else 0) := by
        split_ifs
        · exact hE
        · exact le_rfl
      simp only [Φ]
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul h1,
        ← ENNReal.ofReal_mul (mul_nonneg h1 NNReal.zero_le_coe)]
      exact ENNReal.ofReal_le_ofReal hreal
    · refine ENNReal.mul_lt_top hLc ?_
      rw [lintegral_congr fun b => mul_comm _ _]
      exact hfin
  -- the Haar measure on `M_Q(𝔸)¹`
  set s := Measure.haarScalarFactor μM (Measure.haar : Measure (normOneSubgroup F M[SQ]))
    with hsdef
  have hμs : μM = s • (Measure.haar : Measure (normOneSubgroup F M[SQ])) :=
    Measure.isMulLeftInvariant_eq_smul μM Measure.haar
  have hdisc : LeftCosetSpace.discreteQuotientMeasure
      (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
      (isDiscrete_parabolicRationalNormOneSubgroup _) μM =
      s • LeftCosetSpace.haarQuotientMeasure _
        (isDiscrete_parabolicRationalNormOneSubgroup _) := by
    rw [hμs]
    exact discreteQuotientMeasure_nnreal_smul _ _ _
  rw [hdisc]
  refine Integrable.smul_measure (c := (s : ℝ≥0∞)) ⟨?_, hfinM⟩ ENNReal.coe_ne_top
  refine (Langlands.Global.measurable_comp_out _
    (fun w : normOneSubgroup F M[SQ] => fM (w : AdelicGroupPoints F M[SQ]))
    (hfm.comp measurable_subtype_coe) fun c hc w => ?_).aestronglyMeasurable
  have hc' : (c : AdelicGroupPoints F M[SQ]) ∈
      rationalImage F ((low[SQ]).p (L[SQ, SR, hle])) := by
    obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc
    exact ⟨q, rfl⟩
  exact hfinv _ hc' _

/-- Integrability of the unfolded Levi pairing of a `Γ'` term follows from the rapid decay of
relative truncations (`RelativeTruncationRapidDecayStatement`). This form-pairing estimate adapts
the trace-kernel calculation of Arthur 1981, *The trace formula in invariant form*, §2, pp. 16–17,
to the pairing in Lapid 2011, formula (11), p. 321. The threshold `c₀` comes from
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`. -/
theorem relativeTruncationGammaTermIntegrable_of_rapidDecay
    (h : RelativeTruncationRapidDecayStatement) :
    RelativeTruncationGammaTermIntegrableStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hKS hpos N d rho hsmooth hrho Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay h hG hi hν D hρ
    hKmax hK₀ hKS hpos rho hsmooth hrho
  refine ⟨c₀, fun SQ hSQ SR hRQ hle μM hμM φ ψ hφ hψ g T₁ hT₁ X => ?_⟩
  have := hμM
  exact integrable_gammaTerm_of_torusTranslateDecay hG hi hν D hK₀ hρ rho hsmooth hrho Kinf hSQ hRQ
    hle μM T₁ (fun φ' hφ' => hc₀ SR (hRQ.trans hSQ) φ' hφ' T₁ hT₁) hφ hψ g X

end ArthurTruncation

end Langlands.Global
