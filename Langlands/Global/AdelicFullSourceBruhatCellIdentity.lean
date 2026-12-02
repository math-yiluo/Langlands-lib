import Langlands.Global.AdelicFullSourceWeylCellParameters
import Langlands.Global.AdelicFullSourceBruhatLeviRestriction
import Langlands.Global.AdelicEisensteinFamilyWeylRepresentative
import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicRelativeBruhatRegularPatch
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement

/-! # The Bruhat summand of a full-source cell as a relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I Q)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : ∀ L : StandardIndex F G fam.i fam.ν, IsIwasawaCompact (fam.p L) K)

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Γ" I => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)
local notation "hKmin" => hK (StandardParabolicFamily.indexOfSimpleRoots fam ∅)
local notation "Point" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

attribute [local instance] isClosedImmersion_p closedU

set_option maxHeartbeats 1600000 in
/-- **A full-source Bruhat summand as a relative Eisenstein series.** Let `x` be a full-source
cell of `b` with target index `L`, and let `(w_S, c_S)` be a Weyl conjugation from `P_I` to
`P_L` with retraction `π_S` whose parameter map has chamber transport by `x`. If at `λ` the
combination `∑_l b_l M(w_S, λ) v_l` equals `∑_a coeff_a ψ_a`, the cell's intertwining values
are summable over the target cosets, and each `E_a` is the absolutely summable relative
Eisenstein series of `ψ_a` at `w_S λ` over the target intersection, then
`∑_a coeff_a E_a = ∑_l b_l · E^Q_{Q_x}(M(x, λ) v_l, xλ)`. -/
theorem fullSourceSummand_eq {L : StandardIndex F G fam.i fam.ν} (x : b.Index)
    (hx : b.sourceIndex x = I) (hL : b.targetIndex x = L)
    {q : ℕ} (v : Fin q → Fun) (hv : ∀ l, IsLeftInvariantUnder F G (Γ I) (v l))
    (bl : Fin q → ℂ) (wS : Point) (cS : fam.M L ⟶ fam.M I) (πS : fam.P L ⟶ fam.M L)
    (hπS : fam.l L ≫ πS = 𝟙 (fam.M L))
    (hwS : IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) wS cS)
    (hch : ∀ lam, fam.chamberEmbedding L (parameterRealPart F (fam.P L)
        (weylParameter (fam.l I) cS πS lam)) =
      relativeWeylRealCharacterAction fam.i x.val
        (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam)))
    (lam : ComplexCharacterParameter F (fam.P I))
    (hsum : ∀ l g, Summable (fun c : b.Cosets x => b.intertwiningValue hKmin x (v l) lam
      (((Quotient.out c : rationalImage F (fam.p Q)) : AdelicGroupPoints F G) * g)))
    {k : ℕ} (ψ : Fin k → Fun) (coeff : Fin k → ℂ)
    (hcoeff : ∀ g, ∑ l, bl l * (hK I).intertwiningOperator (hK L) (fam.iU I) (fam.l I)
        (fam.iU L) cS πS wS (v l) lam g = ∑ a, coeff a * ψ a g)
    (Erel : Fin k → Fun)
    (hErel : ∀ a (np : NestedLeviParabolic fam L Q),
      np.HasSummableRelativeSeries
          ((hK L).parameterTwist (ψ a) (weylParameter (fam.l I) cS πS lam)) ∧
        Erel a = np.relativeEisensteinSeries
          ((hK L).parameterTwist (ψ a) (weylParameter (fam.l I) cS πS lam))) :
    ∑ a, coeff a • Erel a = ∑ l, bl l • b.summand hKmin x (v l) lam := by
  subst hL
  set mu := weylParameter (fam.l I) cS πS lam with hmu
  have hval : ∀ l, b.intertwiningValue hKmin x (v l) lam =
      (hK (b.targetIndex x)).parameterTwist
        (fun g => (hK I).intertwiningOperator (hK (b.targetIndex x)) (fam.iU I) (fam.l I)
          (fam.iU (b.targetIndex x)) cS πS wS (v l) lam g) mu := by
    intro l
    have h := b.fullSourceIntertwiningValue_eq_twist hK ⟨x, hx⟩ (v l) (hv l)
    dsimp only at h
    obtain ⟨c, π, hπ, hconj, htw⟩ := h
    have hl := htw lam
    obtain ⟨_, he⟩ := hl
    have hret : weylParameter (F := F) (fam.l I) c π = weylParameter (fam.l I) c πS :=
      weylParameter_retraction_eq (fam.l I) c (fam.isCompatible (b.targetIndex x)).levi hπ hπS
    have hpar : weylParameter (F := F) (fam.l I) c πS = weylParameter (fam.l I) cS πS := by
      apply fam.weylParameter_eq_of_chamberEmbedding_eq
      intro lam'
      rw [fam.chamberEmbedding_weylParameter (b.lift x) hπS hconj lam', b.lift_spec, hch lam']
    rw [he, hret, hpar]
    congr 1
    funext g
    have h1 : (hK I).intertwiningOperator (hK (b.targetIndex x)) (fam.iU I) (fam.l I)
        (fam.iU (b.targetIndex x)) c π (b.lift x).val (v l) lam g =
        (hK I).intertwiningOperator (hK (b.targetIndex x)) (fam.iU I) (fam.l I)
        (fam.iU (b.targetIndex x)) c πS (b.lift x).val (v l) lam g := by
      unfold IsIwasawaCompact.intertwiningOperator
      rw [hret]
    rw [h1]
    exact (hK I).intertwiningOperator_eq_of_weylParameter_eq fam.connectedReductive
      (fam.isCompatible I).parabolic (fam.isUnipotentRadical I) (fam.isCompatible I).levi hπS
      hconj hwS hpar (hK (b.targetIndex x)) (hv l) lam g
  have hinner : ∀ h : AdelicGroupPoints F G,
      ∑ l, bl l * b.intertwiningValue hKmin x (v l) lam h =
        ∑ a, coeff a * (hK (b.targetIndex x)).parameterTwist (ψ a) mu h := by
    intro h
    simp only [hval, IsIwasawaCompact.parameterTwist]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hcoeff h, Finset.sum_mul]
  let np := (b.piece x).target
  funext g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, StandardBruhatConstantTermData.summand]
  have hR : ∑ l, bl l * ∑' c : b.Cosets x, b.intertwiningValue hKmin x (v l) lam
      (((Quotient.out c : rationalImage F (fam.p Q)) : AdelicGroupPoints F G) * g) =
      ∑' c : b.Cosets x, ∑ a, coeff a * (hK (b.targetIndex x)).parameterTwist (ψ a) mu
        (((Quotient.out c : rationalImage F (fam.p Q)) : AdelicGroupPoints F G) * g) := by
    simp_rw [← hinner]
    rw [Summable.tsum_finsetSum (fun l _ => (hsum l g).mul_left (bl l))]
    simp_rw [tsum_mul_left]
  have hLHS : ∑ a, coeff a * Erel a g =
      ∑' c : b.Cosets x, ∑ a, coeff a * (hK (b.targetIndex x)).parameterTwist (ψ a) mu
        (((Quotient.out c : rationalImage F (fam.p Q)) : AdelicGroupPoints F G) * g) := by
    rw [Summable.tsum_finsetSum (fun a _ => ((hErel a np).1 g).mul_left (coeff a))]
    simp_rw [tsum_mul_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hErel a np).2]
    rfl
  rw [hLHS, hR]

section Regularity

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

set_option quotPrecheck false in
local notation "root[" sfam "," J "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (J).val, (sfam).f J⟩, (sfam).isCompatible J⟩ :
    ParabolicRootPresentation ((sfam).p J) ((sfam).l J) ((sfam).a J))

omit [NumberField F] in
/-- The real part of the intrinsic restriction of a parameter depends only on its real part. -/
theorem parameterRealPart_intrinsicNestedParameterEquiv_congr {L : StandardIndex F G fam.i fam.ν}
    (hLQ : L ≤ Q) {mu mu' : ComplexCharacterParameter F (fam.P L)}
    (h : parameterRealPart F (fam.P L) mu = parameterRealPart F (fam.P L) mu') :
    parameterRealPart F _ (fam.intrinsicNestedParameterEquiv hLQ mu) =
      parameterRealPart F _ (fam.intrinsicNestedParameterEquiv hLQ mu') := by
  have he (z : ComplexCharacterParameter F (fam.P L)) :
      fam.intrinsicNestedParameterEquiv hLQ z =
        parameterRestrict (fam.intrinsicNestedParabolicHom hLQ) z :=
    LinearMap.congr_fun (fam.intrinsicNestedParameterEquiv_toLinearMap hLQ) z
  rw [he, he, parameterRealPart_parameterRestrict, parameterRealPart_parameterRestrict, h]

variable [Fintype (relativeWeylGroup fam.i)]

private local instance cellMonoRoot (L : StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  (fam.rootPresentation L).mono_groupHom_f

set_option maxHeartbeats 1600000 in
/-- **Intrinsic regularity for a parameter map with a cell's chamber transport.** Let `x` be a
cell of `b` with target index `L ≤ Q`. Assume the parameter map `weylParameter (fam.l I) cS πS`,
built from `cS : fam.M L ⟶ fam.M I` and `πS : fam.P L ⟶ fam.M L`, has chamber transport by `x`
on the real parts. For every threshold `R` there is a threshold `R'` in the standard root
presentation of `P_I` such that the image of every `R'`-regular parameter, after intrinsic
restriction, is `R`-regular for the intrinsic root presentation of `P_L ∩ M_Q` in `M_Q`. -/
theorem exists_intrinsicRegular_weylParameter (x : b.Index) {L : StandardIndex F G fam.i fam.ν}
    (hL : b.targetIndex x = L) (hLQ : L ≤ Q) {cS : fam.M L ⟶ fam.M I} {πS : fam.P L ⟶ fam.M L}
    (hch : ∀ lam, fam.chamberEmbedding L (parameterRealPart F (fam.P L)
        (weylParameter (fam.l I) cS πS lam)) =
      relativeWeylRealCharacterAction fam.i x.val
        (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam)))
    (R : ℝ) :
    ∃ R' : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
      (fam.rootPresentation I).IsRegularParameter
          (fam.isCompatible I).splitComponent.1.isSplitSubtorus.1
          fam.maximalSplit.isSplitSubtorus.1 R' lam →
        (root[fam.intrinsicStandardFamily Q, fam.intrinsicStandardIndex Q L hLQ]).IsRegularParameter
          ((fam.intrinsicStandardFamily Q).isCompatible
            (fam.intrinsicStandardIndex Q L hLQ)).splitComponent.1.isSplitSubtorus.1
          fam.maximalSplit.isSplitSubtorus.1 R
          (fam.intrinsicNestedParameterEquiv hLQ (weylParameter (fam.l I) cS πS lam)) := by
  subst hL
  obtain ⟨S, hS⟩ := b.transferRegularity x R
  refine ⟨S, fun lam hlam => ?_⟩
  have h := hS lam (by convert hlam)
  have hre : parameterRealPart F (fam.P (b.targetIndex x)) (weylParameter (fam.l I) cS πS lam) =
      parameterRealPart F (fam.P (b.targetIndex x)) (b.transportedParameter x lam) := by
    apply fam.chamberEmbedding_injective
    rw [hch lam]
    have h' := fam.standardBruhatParameter I (b.sourceIndex x) (b.targetIndex x)
      (b.piece x).source.inclusion (b.lift x) (b.piece x).conjugation (b.targetLeviRetraction x)
      (b.piece x).source.inclusion_comp (b.targetLeviRetraction_comp x) (b.piece x).weylLevi lam
    rw [b.lift_spec x] at h'
    exact h'.symm
  have hre' := parameterRealPart_intrinsicNestedParameterEquiv_congr hLQ hre
  unfold ParabolicRootPresentation.IsRegularParameter at h ⊢
  rw [hre']
  convert h using 0

/-- A finite family of thresholds has a common upper bound. -/
theorem exists_threshold_ge {Ix : Type*} [Finite Ix] (R : Ix → ℝ) : ∃ R₀ : ℝ, ∀ j, R j ≤ R₀ :=
  Finite.exists_le R

set_option maxHeartbeats 3200000 in
/-- **A full-source Bruhat summand as a relative Eisenstein series at regular parameters.** Let
`x` be a full-source cell of `b` with target index `L ≤ Q`, and let `(w_S, c_S)` be a Weyl
conjugation from `P_I` to `P_L` with retraction `π_S` whose parameter map has chamber transport
by `x`. Let `v_l` be automorphic forms on `U_I(𝔸) M_I(F) \ G(𝔸)`. Suppose that above some
threshold `∑_l b_l(λ) M(w_S, λ) v_l = ∑_a coeff_a(λ) ψ_a`, and that each `Erel_a` agrees with the
absolutely summable relative Eisenstein series of `ψ_a` at every parameter of `P_L` sufficiently
regular for the intrinsic root presentation of `P_L ∩ M_Q` in `M_Q`. Then there is `R` such that
`∑_a coeff_a(λ) Erel_a(w_S λ) = ∑_l b_l(λ) · E^Q_{Q_x}(M(x, λ) v_l, xλ)` whenever
`R < ⟨Re λ|_T, α^∨⟩` for every simple root `α ∉ I`. -/
theorem exists_threshold_fullSourceSummand_eq (D : RelativeRootReflectionData fam.i)
    (hKmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (x : b.Index) (hx : b.sourceIndex x = I) {L : StandardIndex F G fam.i fam.ν}
    (hL : b.targetIndex x = L) (hLQ : L ≤ Q)
    {q : ℕ} (v : Fin q → Fun)
    (hv : ∀ l, fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I (v l))
    (bl : Fin q → ComplexCharacterParameter F (fam.P I) → ℂ)
    (wS : Point) (cS : fam.M L ⟶ fam.M I) (πS : fam.P L ⟶ fam.M L)
    (hπS : fam.l L ≫ πS = 𝟙 (fam.M L))
    (hwS : IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) wS cS)
    (hch : ∀ lam, fam.chamberEmbedding L (parameterRealPart F (fam.P L)
        (weylParameter (fam.l I) cS πS lam)) =
      relativeWeylRealCharacterAction fam.i x.val
        (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam)))
    {k : ℕ} (ψ : Fin k → Fun) (coeff : Fin k → ComplexCharacterParameter F (fam.P I) → ℂ)
    (hcoeff : ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
      (∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
        R < RealTorusSpace.pair fam.T (fam.torusRestrictReal I (parameterRealPart F _ lam))
          (ArthurTruncation.corootVector D α)) →
      ∀ g, ∑ l, bl l lam * (hK I).intertwiningOperator (hK L) (fam.iU I) (fam.l I)
          (fam.iU L) cS πS wS (v l) lam g = ∑ a, coeff a lam * ψ a g)
    (Erel : Fin k → ComplexCharacterParameter F (fam.P L) → Fun)
    (hErel : ∀ a, ∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P L),
      (root[fam.intrinsicStandardFamily Q, fam.intrinsicStandardIndex Q L hLQ]).IsRegularParameter
          ((fam.intrinsicStandardFamily Q).isCompatible
            (fam.intrinsicStandardIndex Q L hLQ)).splitComponent.1.isSplitSubtorus.1
          fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLQ mu) →
        ∀ np : NestedLeviParabolic fam L Q,
          np.HasSummableRelativeSeries ((hK L).parameterTwist (ψ a) mu) ∧
          Erel a mu = np.relativeEisensteinSeries ((hK L).parameterTwist (ψ a) mu)) :
    ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
      (∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
        R < RealTorusSpace.pair fam.T (fam.torusRestrictReal I (parameterRealPart F _ lam))
          (ArthurTruncation.corootVector D α)) →
      ∑ a, coeff a lam • Erel a (weylParameter (fam.l I) cS πS lam) =
        ∑ l, bl l lam • b.summand hKmin x (v l) lam := by
  let hA : IsSplitTorus (fam.A I).toGrp := (fam.isCompatible I).splitComponent.1.isSplitSubtorus.1
  let hT : IsSplitTorus fam.T.toGrp := fam.maximalSplit.isSplitSubtorus.1
  obtain ⟨Rc, hRc⟩ := hcoeff
  have hb (l : Fin q) := standardBruhatConstantTerm b (hK I) hKmin (fam.rootPresentation I) hA hT
    rho hsmooth hKmax hrho (v l) (hv l)
  choose Rb hRb using hb
  have hb' (l : Fin q) := fam.exists_isRegularParameter_of_coroot_lt D I hA hT (Rb l)
  choose Rb' hRb' using hb'
  choose Ra hRa using hErel
  have ha' (a : Fin k) := b.exists_intrinsicRegular_weylParameter x hL hLQ hch (Ra a)
  choose Ra' hRa' using ha'
  have ha'' (a : Fin k) := fam.exists_isRegularParameter_of_coroot_lt D I hA hT (Ra' a)
  choose Ra'' hRa'' using ha''
  obtain ⟨Mb, hMb⟩ := exists_threshold_ge Rb'
  obtain ⟨Ma, hMa⟩ := exists_threshold_ge Ra''
  refine ⟨max Rc (max Mb Ma), fun lam hlam => ?_⟩
  have hreg : ∀ R₀ ≤ max Rc (max Mb Ma), ∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
      R₀ < RealTorusSpace.pair fam.T (fam.torusRestrictReal I (parameterRealPart F _ lam))
        (ArthurTruncation.corootVector D α) :=
    fun R₀ hR₀ α hα hαI => lt_of_le_of_lt hR₀ (hlam α hα hαI)
  have hsum : ∀ l g, Summable (fun c : b.Cosets x => b.intertwiningValue hKmin x (v l) lam
      (((Quotient.out c : rationalImage F (fam.p Q)) : AdelicGroupPoints F G) * g)) := by
    intro l g
    have hr := hRb' l lam (hreg _ ((hMb l).trans ((le_max_left _ _).trans (le_max_right _ _))))
    exact (hRb l lam hr).2.1 x g
  refine b.fullSourceSummand_eq hK x hx hL v (fun l => (hv l).1) (fun l => bl l lam) wS cS πS
    hπS hwS hch lam hsum ψ (fun a => coeff a lam) (hRc lam (hreg _ (le_max_left _ _)))
    (fun a => Erel a (weylParameter (fam.l I) cS πS lam)) (fun a np => ?_)
  have hr := hRa'' a lam (hreg _ ((hMa a).trans ((le_max_right _ _).trans (le_max_right _ _))))
  exact hRa a _ (hRa' a lam hr) np

end Regularity

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
