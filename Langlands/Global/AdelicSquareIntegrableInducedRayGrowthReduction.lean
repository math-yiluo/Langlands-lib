import Langlands.Global.AdelicSiegelExponentSubunitarity
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicTemperedVanishingReduction
import Langlands.Automorphic.GroupSchemeActualDifferential

/-! # Relative ray growth of constant terms from Siegel chamber growth

For a square-integrable inducing form `φ ∈ A²_{P_I}` and `Q ≤ I`, the logarithmic Siegel
chamber bound of `φ` passes to the constant term `φ_Q`, and gives a bound of `φ_Q` by the
half modulus of `P_Q` times a polynomial along the powers of a split point of `P_Q` whose
image is a Siegel torus point. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  AdelicSubgroupPoints RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "Torus" => PositiveRealTorus.intrinsicSubgroup F T₀
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "H" => adelicHeight F G rho
local notation "rad(" J ")" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)

/-- Probability averaging along a standard unipotent radical preserves the logarithmic
Siegel chamber bound of a function that is left invariant under the rational points of
that radical. -/
private theorem hasSiegelChamberGrowth_constantTerm_of_radicalInvariant
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hρ : IsClosedSubgroup rho)
    (J : StandardIndex F G fam.i fam.ν) {f : A → ℂ}
    (hf : fam.HasSiegelChamberGrowth j rho f)
    (hInv : ∀ q ∈ rationalImage F (fam.iU J ≫ fam.p J), ∀ g, f (q * g) = f g) :
    fam.HasSiegelChamberGrowth j rho (fam.constantTerm J f) := by
  intro t Ω hΩ
  let U₀ := Standard.unipotentScheme fam.i fam.ν ∅
  let i₀ := Standard.unipotentHom fam.i fam.ν ∅
  have h₀ := Standard.isClosedSubgroup_unipotentHom fam.i fam.ν ∅
  have : IsAffine U₀.X.left := isAffine_left_of_isClosedSubgroup F i₀ h₀
  let V := adelicPoints F G (rad(J))
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G (rad(J))
  let Q := RationalQuotient F G (rad(J))
  let : IsClosed (V : Set A) := isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
  let : CompactSpace Q := fam.compactSpace_radicalRationalQuotient J
  let mQ := normalizedRationalQuotientHaarMeasure F G (rad(J))
  let : IsProbabilityMeasure mQ := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G (rad(J))
  obtain ⟨E, hE, hRep⟩ := ArthurTruncation.exists_compact_radical_representatives (F := F) (rad(J))
  have hle : V ≤ standardUnipotentImage F G fam.T fam.i fam.ν := by
    rw [AdelicSiegelFactors.standardUnipotentImage_eq]
    change (rad(J)).carrier _ ≤ (standardUnipotent fam.i fam.ν ∅).carrier _
    rw [fam.range_radical_eq_standardUnipotent J]
    exact (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
      fam.generic).1 ∅ J.val (Set.empty_subset _) J.property).2 (Set.empty_subset _)).2 _
  let e := rangeEquiv F i₀ (isClosedEmbedding_map_of_isClosedSubgroup F i₀ h₀).isEmbedding
  let b (u : V) : AdelicGroupPoints F U₀ := e.symm (Subgroup.inclusion hle u)
  have hb : Continuous b := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he (u : V) : map F U₀ G i₀ (b u) = u.val := by
    exact map_rangeEquiv_symm F i₀ _ (Subgroup.inclusion hle u)
  obtain ⟨E', hE', hConj⟩ := exists_isCompact_conj_unipotent fam.connectedReductive hsetup rho hρ
    (b '' E) (hE.image hb) t
  obtain ⟨m, C, hC, hBound⟩ := hf t (E' * Ω) (hE'.mul hΩ)
  refine ⟨m, C, hC, fun a ha w hw => ?_⟩
  let x := aG a * w
  let integrand : Q → ℂ := fun q => f ((Quotient.out q : V).val * x)
  let l : Q → ℂ := LeftCosetSpace.lift Γ (fun u : V => f (u.val * x)) (fun r u => by
    obtain ⟨r₀, hr₀⟩ := (mem_rationalSubgroup_range_iff (fam.iU J ≫ fam.p J) r.val).mp r.property
    change map F (fam.U J) G (fam.iU J ≫ fam.p J) (rational F (fam.U J) r₀) = r.val.val at hr₀
    change f ((r.val.val * u.val) * x) = f (u.val * x)
    rw [mul_assoc, ← hr₀]
    exact hInv _ ⟨r₀, rfl⟩ _)
  change ‖∫ q, integrand q ∂mQ‖ ≤ _
  refine (norm_integral_le_of_norm_le_const
    (C := C * Real.sqrt (δ a) * (1 + Real.log (H (aG a))) ^ m)
    (Eventually.of_forall fun q => ?_)).trans_eq (by simp)
  obtain ⟨u, hu, hq⟩ := hRep q
  have hiq : integrand q = f (u.val * x) := by
    change l (LeftCosetSpace.mk Γ (Quotient.out q)) = l (LeftCosetSpace.mk Γ u)
    exact congrArg l ((Quotient.out_eq q).trans hq.symm)
  have hm : (aG a)⁻¹ * u.val * aG a ∈ E' := by
    have h := hConj (b u) ⟨u, hu, rfl⟩ a ha
    rwa [he u] at h
  rw [hiq]
  have hx : u.val * x = aG a * (((aG a)⁻¹ * u.val * aG a) * w) := by
    dsimp only [x]
    group
  rw [hx]
  exact hBound a ha _ (Set.mul_mem_mul hm hw)

/-- A Siegel chamber bound on a function left invariant under the rational points of the
unipotent radical of `P_Q` gives the half-modulus bound for its constant term along `P_Q` on
the powers of a split point of `P_Q` whose image is a Siegel torus point with all powers in
the weak chamber of threshold one. -/
theorem constantTerm_rayGrowth_of_siegelChamberGrowth
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hρ : IsClosedSubgroup rho)
    (Q : StandardIndex F G fam.i fam.ν) {f : A → ℂ}
    (hf : fam.HasSiegelChamberGrowth j rho f)
    (hInv : ∀ q ∈ rationalImage F (fam.iU Q ≫ fam.p Q), ∀ g, f (q * g) = f g)
    (r : Torus)
    (hr : ∀ n : ℕ, r ^ n ∈ PositiveRealTorus.weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν 1)
    (a : fam.positiveSplitComponent Q) (ha : map F (fam.P Q) G (fam.p Q) a.val = aG r) :
    ∀ g, ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ,
      ‖fam.constantTerm Q f ((map F (fam.P Q) G (fam.p Q) a.val) ^ n * g)‖ ≤
        C * ‖fam.halfModulus Q a.val‖ ^ n * (1 + (n : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro g
    have hsub := subsingleton_adelicGroupPoints_of_rank_zero rho hρ
    let := fam.isClosedImmersion_p Q
    have ha1 : a.val = 1 :=
      (isClosedEmbedding_map F (fam.P Q) G (fam.p Q)).injective (Subsingleton.elim _ _)
    refine ⟨‖fam.constantTerm Q f g‖, 0, fun n => ?_⟩
    rw [ha1, Subsingleton.elim ((map F (fam.P Q) G (fam.p Q) 1) ^ n * g) g]
    have h1 : fam.halfModulus Q 1 = 1 := by
      simp [halfModulus, parameterPower, characterLog_one]
    simp [h1]
  · exact fam.hasRayGrowth_of_siegelChamberGrowth j rho Q standardNestedHalfModulusCompatibility
      hsetup hN (hasSiegelChamberGrowth_constantTerm_of_radicalInvariant fam j rho hsetup hρ Q hf hInv)
      r 1 hr a ha

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions

/-- Siegel chamber growth of square-integrable inducing forms: every `φ ∈ A²_{P_J}` has the
logarithmic Siegel chamber bound `|φ(a w)| ≤ C δ(a)^{1/2} (1 + log H(a))^m` on every algebraic
Siegel setup of `G`. -/
def SquareIntegrableInducedChamberGrowthStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    ∀ (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K →
    ∀ (fam : StandardParabolicFamily F G) (hK : IsIwasawaCompact (fam.p fam.bot) K)
      (J : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) φ →
    ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
      IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
      fam.HasSiegelChamberGrowth j rho φ

/-- **Reduction.** Siegel chamber growth of square-integrable inducing forms implies the
relative ray bound. Let `Q ≤ I`, `φ ∈ A²_{P_I}`, `α ∈ I \ Q` a simple root, and `r` a Siegel
torus point supported on `α` whose powers `r^n` all lie in the weak chamber of threshold one.
Let `a` be a fixed point of the positive split component of `P_Q` with `p(a) = a_G(r)`. Then
for each `g` the constant term `φ_Q`, evaluated at `p(a)^n g`, satisfies
`|φ_Q(p(a)^n g)| ≤ C |δ_{P_Q}^{1/2}(a)|^n (1 + n)^k` for all `n`. -/
def SquareIntegrableInducedRayGrowthReductionStatement : Prop :=
  SquareIntegrableInducedChamberGrowthStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (h₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K h₀.isCompact rho hsmooth
          (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
        ∀ (Q : StandardIndex F G fam.i fam.ν), Q ≤ I →
          ∀ α : simpleRelativeRoots fam.i fam.ν, α.val ∈ I.val → α.val ∉ Q.val →
            ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
              IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
              ∀ r : intrinsicSubgroup F T₀,
                (∀ (β : simpleRelativeRoots fam.i fam.ν), β ≠ α →
                  characterLog F T₀.toGrp r.val (j ≫ β.val) = 0) →
                0 < characterLog F T₀.toGrp r.val (j ≫ α.val) →
                (∀ n : ℕ, r ^ n ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν 1) →
                ∀ a : fam.positiveSplitComponent Q,
                  map F (fam.P Q) G (fam.p Q) a.val = positiveMap F G fam.T fam.i T₀ j r →
                  ∀ g : AdelicGroupPoints F G, ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ,
                    ‖fam.constantTerm Q φ ((map F (fam.P Q) G (fam.p Q) a.val) ^ n * g)‖ ≤
                      C * ‖fam.halfModulus Q a.val‖ ^ n * (1 + (n : ℝ)) ^ k

/-- Proof of `SquareIntegrableInducedRayGrowthReductionStatement`: the chamber bound for `φ`
passes to `φ_Q` by averaging over the rational quotient of the unipotent radical of `P_Q`,
and the chamber bound for `φ_Q` gives the bound on the powers of the split point. -/
theorem squareIntegrableInducedRayGrowthReduction :
    SquareIntegrableInducedRayGrowthReductionStatement := by
  intro hGrowth F _ _ G _ _ _ fam K h₀ hKmax _ N d rho hsmooth hrho I φ hφ Q hQI _ _ _ T₀ j hS r _ _
    hPower a ha
  exact fam.constantTerm_rayGrowth_of_siegelChamberGrowth j rho hS hrho Q
    (hGrowth F G K rho hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth) hKmax fam h₀
      I φ hφ T₀ j hS)
    (fun q hq g => hφ.1.1 q (fam.rationalRadicalImage_le_of_le hQI hq) g) r hPower a ha

end Langlands.Global
