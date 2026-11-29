import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayReduction
import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicSiegelSetupConjugacyStatement
import Langlands.Global.AdelicConeShiftEquationDecay
import Langlands.Global.AdelicSiegelPointTorusFactor

/-! # Siegel-set decay of `A^2_P` on the Levi from decay on the ambient chamber

`SquareIntegrableInducedFormAmbientDecayStatement` asks that a square-integrable inducing form
`φ` on `G(𝔸)` for the standard parabolic `P = 𝓕.p J` satisfy
`HasSiegelLogDecayAlongLevi` for every algebraic Siegel setup of `G` on the maximal split torus
of the family: rapid logarithmic decay relative to `δ₀^{1/2}` on the weak simple-root chambers of
`G` whose simple-root logarithms outside `J` are bounded above, uniformly for right factors in a
compact set. `squareIntegrableInducedFormSiegelDecay_of_ambientDecay` derives
`SquareIntegrableInducedFormSiegelDecayStatement` from it and `SiegelSetupConjugacyStatement`,
through the Levi chamber estimate `StandardParabolicFamily.exists_leviChamberLogDecay`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  AdelicSiegelFactors

/-- **Ambient chamber decay of square-integrable inducing forms.** For the hypotheses of
`SquareIntegrableInducedFormSiegelDecayStatement` together with `0 < N`, and for every algebraic
Siegel setup `(𝓕.T, 𝓕.i, 𝓕.ν, T₀, j)` of `G`, the form `φ` satisfies
`𝓕.HasSiegelLogDecayAlongLevi j rho J φ`: for every threshold `t`, compact `Ω ⊆ G(𝔸)`, bound
`B ≥ 0` and `p : ℕ` there is `C ≥ 0` with `‖φ(a x)‖ σ(a)^p ≤ C δ₀(a)^{1/2}` for `a` in the weak
chamber of threshold `t` whose simple-root logarithms outside `J` are at most `B`, and `x ∈ Ω`.
It follows from square integrability by the argument of the proof of Mœglin–Waldspurger I.4.11,
carried out relative to `P_J` on `G`; the paired Markdown describes the derivation. -/
def SquareIntegrableInducedFormAmbientDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → 0 < N →
    ∀ (𝓕 : StandardParabolicFamily F G) (hK : IsIwasawaCompact (𝓕.p 𝓕.bot) K)
      (J : StandardIndex F G 𝓕.i 𝓕.ν) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (𝓕.p J) (𝓕.iU J) (𝓕.l J) φ →
    ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ 𝓕.T),
      IsSiegelAlgebraicSetup F G 𝓕.T 𝓕.i 𝓕.ν T₀ j →
      𝓕.HasSiegelLogDecayAlongLevi j rho J φ

namespace StandardParabolicFamily

open PositiveRealTorus RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

/-- A split-component equivariant function is an eigenvector of the positive split component
with the normalized parameter `0`. -/
theorem splitComponentRepresentation_eq_of_isSplitComponentEquivariant
    {φ : AdelicGroupPoints F G → ℂ} (hφ : IsSplitComponentEquivariant (fam.p J) (fam.l J) φ)
    (b : fam.positiveSplitComponent J) :
    fam.splitComponentRepresentation J b φ =
      parameterPower F (fam.P J) (0 + halfModulusParameter F (fam.P J)) b.val • φ := by
  obtain ⟨b', hb', hbeq⟩ := b.property
  have hm : map F (fam.A J).toGrp (fam.M J) (fam.a J) b' ∈
      RestrictionSplitCentre.canonicalSubgroup F (fam.M J) := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
      (fam.isCompatible J).splitComponent]
    exact ⟨b', hb', rfl⟩
  have hbl : map F (fam.M J) (fam.P J) (fam.l J) (map F (fam.A J).toGrp (fam.M J) (fam.a J) b') =
      b.val := by
    rw [← map_comp_apply_of_hom]
    exact hbeq
  funext g
  rw [zero_add]
  change φ (map F (fam.P J) G (fam.p J) b.val * g) =
    parameterPower F (fam.P J) (halfModulusParameter F (fam.P J)) b.val * φ g
  rw [← hbl]
  exact hφ _ hm g

section LeviSetup

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "mG" => map F (fam.M J) G (fam.l J ≫ fam.p J)
local notation "ρM" => rho.restrict (fam.l J ≫ fam.p J)

/-- Decay on the Siegel sets of the Levi for its Siegel setup on the maximal split torus of the
family, uniformly for a compact right factor in `G(𝔸)`. -/
theorem exists_leviSiegelDecay_of_ambientDecay
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {j : T₀ ⟶ fam.T}
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j)
    (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {φ : AdelicGroupPoints F G → ℂ} (hDecay : fam.HasSiegelLogDecayAlongLevi j rho J φ)
    (hφ : IsSplitComponentEquivariant (fam.p J) (fam.l J) φ)
    {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} {k : T₁ ⟶ fam.T}
    (hsetupM : IsSiegelAlgebraicSetup F (fam.M J) fam.T (fam.torus J) fam.ν T₁ k)
    (C : CompactFactors F (fam.M J) (Standard.unipotentScheme (fam.torus J) fam.ν ∅)
      (Standard.leviScheme (fam.torus J) fam.ν ∅))
    (t : ℝ≥0ˣ) {Ω : Set (AdelicGroupPoints F (fam.M J))} (hΩ : IsCompact Ω)
    {Ω' : Set (AdelicGroupPoints F G)} (hΩ' : IsCompact Ω') (n : ℕ) :
    ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T₁) (x : AdelicGroupPoints F (fam.M J)),
      IsSiegelPoint F (fam.M J) fam.T (fam.torus J) fam.ν T₁ k C t Ω a x →
      x ∈ normOneSubgroup F (fam.M J) →
      ∀ w ∈ Ω', ‖φ (mG x * w)‖ * adelicLogHeight F (fam.M J) ρM x ^ n ≤
        B * Real.sqrt (siegelModulus F (fam.M J) fam.T (fam.torus J) fam.ν T₁ k a) := by
  have hM : IsConnectedReductive (fam.M J) := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  have hιc : IsClosedSubgroup (fam.l J ≫ fam.p J) := fam.isClosedSubgroup_levi J
  have hρM : IsClosedSubgroup ρM :=
    show IsClosedSubgroup ((fam.l J ≫ fam.p J) ≫ rho) from hιc.comp hrho
  obtain ⟨Y, hY, hYmem⟩ := exists_isCompact_siegelPoint_eq_mul hM hsetupM ρM hρM C t hΩ
  obtain ⟨c, hc, hH⟩ := ConeShiftDecay.exists_adelicLogHeight_le hM hsetupM ρM hY
  let Ω'' : Set (AdelicGroupPoints F G) := mG '' Y * Ω'
  have hΩ'' : IsCompact Ω'' :=
    (hY.image (map F (fam.M J) G (fam.l J ≫ fam.p J)).continuous).mul hΩ'
  obtain ⟨C₀, hC₀, hD⟩ := fam.exists_leviChamberLogDecay j rho J k hsetup hsetupM hN hrho hDecay
    (lam := 0) (map_zero _)
    (fam.splitComponentRepresentation_eq_of_isSplitComponentEquivariant J hφ) t Ω'' hΩ'' n
  have hFin : (simpleRelativeRoots (fam.torus J) fam.ν).Finite :=
    (fam.isMaximalSplitTorus_torus J).isSplitSubtorus.1.finite_simpleRelativeRoots
      (fam.torus J) fam.ν
  refine ⟨c ^ n * C₀, fun a x hx hx1 w hw => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hYmem a x hx hx1
  obtain ⟨-, -, -, -, -, -, ha, -⟩ := hx
  -- the logarithmic height of `a y` is at most a multiple of the root size of `a`
  have hσr1 : 1 ≤ siegelRootLogSize (fam.torus J) fam.ν k a :=
    one_le_siegelRootLogSize (fam.torus J) fam.ν k a
  have hR : ∀ β ∈ simpleRelativeRoots (fam.torus J) fam.ν,
      |logNormHom F T₁ a.val (k ≫ β)| ≤ siegelRootLogSize (fam.torus J) fam.ν k a - 1 := by
    intro β hβ
    have : Finite (simpleRelativeRoots (fam.torus J) fam.ν) := hFin.to_subtype
    rw [siegelRootLogSize, add_sub_cancel_left]
    exact single_le_finsum
      (f := fun α : simpleRelativeRoots (fam.torus J) fam.ν =>
        |characterLog F T₁.toGrp a.val (k ≫ α.val)|)
      (⟨β, hβ⟩ : simpleRelativeRoots (fam.torus J) fam.ν)
      (Set.toFinite _) (fun _ => abs_nonneg _)
  have hHx := hH a _ (by linarith) hR y hy
  rw [add_sub_cancel] at hHx
  -- the decay of `φ` on the Levi chamber
  have hmem : mG y * w ∈ Ω'' := Set.mul_mem_mul ⟨y, hy, rfl⟩ hw
  have hDa := hD a ha (mG y * w) hmem
  have hpt : mG (positiveMap F (fam.M J) fam.T (fam.torus J) T₁ k a * y) * w =
      mG (positiveMap F (fam.M J) fam.T (fam.torus J) T₁ k a) * (mG y * w) := by
    rw [map_mul, mul_assoc]
  have hσ0 : 0 ≤ adelicLogHeight F (fam.M J) ρM
      (positiveMap F (fam.M J) fam.T (fam.torus J) T₁ k a * y) :=
    zero_le_one.trans (one_le_adelicLogHeight _ _)
  rw [hpt]
  calc _ ≤ ‖φ (mG (positiveMap F (fam.M J) fam.T (fam.torus J) T₁ k a) * (mG y * w))‖ *
        (c * siegelRootLogSize (fam.torus J) fam.ν k a) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0 hHx n) (norm_nonneg _)
    _ = c ^ n * (‖φ (mG (positiveMap F (fam.M J) fam.T (fam.torus J) T₁ k a) * (mG y * w))‖ *
        siegelRootLogSize (fam.torus J) fam.ν k a ^ n) := by ring
    _ ≤ c ^ n * (C₀ * Real.sqrt
        (siegelModulus F (fam.M J) fam.T (fam.torus J) fam.ν T₁ k a)) :=
        mul_le_mul_of_nonneg_left hDa (pow_nonneg hc n)
    _ = _ := by ring

end LeviSetup

end StandardParabolicFamily

/-- **Reduction to the ambient chamber decay.** `SquareIntegrableInducedFormSiegelDecayStatement`
follows from `SquareIntegrableInducedFormAmbientDecayStatement` and
`SiegelSetupConjugacyStatement`. -/
theorem squareIntegrableInducedFormSiegelDecay_of_ambientDecay
    (hC : SiegelSetupConjugacyStatement)
    (hA : SquareIntegrableInducedFormAmbientDecayStatement) :
    SquareIntegrableInducedFormSiegelDecayStatement := by
  intro F _ _ G _ _ _ hred K N d rho hsmooth hcalc hKmax hrho 𝓕 hK J φ hφ T i ν T₀ j hsetup
    C t Ω hΩ n
  have hM : IsConnectedReductive (𝓕.M J) := (𝓕.isCompatible J).levi.isConnectedReductive
  have hιc : IsClosedSubgroup (𝓕.l J ≫ 𝓕.p J) := 𝓕.isClosedSubgroup_levi J
  have hρM : IsClosedSubgroup (rho.restrict (𝓕.l J ≫ 𝓕.p J)) :=
    show IsClosedSubgroup ((𝓕.l J ≫ 𝓕.p J) ≫ rho) from hιc.comp hrho
  have hinvφ : ∀ q ∈ rationalSubgroup F (𝓕.M J), ∀ g : AdelicGroupPoints F G,
      φ (map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J) q * g) = φ g := by
    intro q hq g
    rw [InducedInnerProductIntegrable.map_comp_apply]
    exact hφ.1.1 _ (InducedInnerProductIntegrable.map_map_mem_parabolicQuotientSubgroup
      (𝓕.p J) (𝓕.iU J) (𝓕.l J) hq) g
  have hσpos : ∀ x : AdelicGroupPoints F (𝓕.M J),
      0 < adelicLogHeight F (𝓕.M J) (rho.restrict (𝓕.l J ≫ 𝓕.p J)) x :=
    fun x => zero_lt_one.trans_le (one_le_adelicLogHeight _ _)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `G(𝔸)` and `M(𝔸)` are trivial
    have hsub : Subsingleton (AdelicGroupPoints F G) :=
      ⟨fun _ _ => (RepresentationGrowth.isClosedEmbedding_adelicMatrix F G rho hrho).injective
        (Units.ext (Matrix.ext fun i => Fin.elim0 i))⟩
    have hsubM : Subsingleton (AdelicGroupPoints F (𝓕.M J)) :=
      ⟨fun _ _ => (isClosedEmbedding_map_of_isClosedSubgroup F (𝓕.l J ≫ 𝓕.p J) hιc).injective
        (Subsingleton.elim _ _)⟩
    have hiC : IsClosedSubgroup i := hsetup.1.1.2
    have : IsAffineHom T.X.hom := hsetup.1.1.1.isAffineHom
    have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
    refine ⟨‖φ 1‖ * adelicLogHeight F (𝓕.M J) (rho.restrict (𝓕.l J ≫ 𝓕.p J)) 1 ^ n,
      fun a x _ _ k _ => ?_⟩
    have ht1 : PositiveRealTorus.pointMap F T₀.toGrp T.toGrp (Adeles F)
        (CommGroupScheme.groupHom j) a.val = 1 := by
      apply (isClosedEmbedding_map_of_isClosedSubgroup F i hiC).injective
      exact Subsingleton.elim _ _
    have hδ1 : siegelModulus F (𝓕.M J) T i ν T₀ j a = 1 := by
      unfold siegelModulus
      refine finprod_mem_of_eqOn_one fun β _ => ?_
      rw [PositiveRealTorus.normCharacter_pullback, ht1, map_one]
      simp
    rw [hδ1, Real.sqrt_one, mul_one, Subsingleton.elim x 1, Subsingleton.elim (_ * k) 1,
      mul_div_assoc, div_self (pow_ne_zero _ (hσpos 1).ne'), mul_one]
  -- the ambient decay for the Siegel setup of `G` on the maximal split torus of the family
  obtain ⟨T₀G, jG, hsetupG⟩ := exists_isSiegelAlgebraicSetup 𝓕.connectedReductive 𝓕.i
    𝓕.maximalSplit 𝓕.ν 𝓕.generic
  have hDecay := hA F G hred K rho hsmooth hcalc hKmax hrho hN 𝓕 hK J φ hφ T₀G jG hsetupG
  -- the Levi setup of the family and the conjugacy
  obtain ⟨T₁, k, hsetupM⟩ := 𝓕.exists_leviSiegelAlgebraicSetup J
  obtain ⟨q, hq, C', t', Ω₁, hΩ₁, hconj⟩ := hC F (𝓕.M J) hM T i ν T₀ j hsetup 𝓕.T (𝓕.torus J)
    𝓕.ν T₁ k hsetupM C t Ω hΩ
  obtain ⟨B, hB⟩ := 𝓕.exists_leviSiegelDecay_of_ambientDecay J rho hsetupG hN hrho hDecay hφ.2.1
    hsetupM C' t' hΩ₁ hK.isCompact n
  obtain ⟨L, hL1, hL⟩ :=
    exists_adelicLogHeight_mul_left_le (rho.restrict (𝓕.l J ≫ 𝓕.p J)) hρM q⁻¹
  refine ⟨L ^ n * B, fun a x hx hx1 kk hkk => ?_⟩
  obtain ⟨a', ha', hδ'⟩ := hconj a x hx
  have hqx1 : q * x ∈ normOneSubgroup F (𝓕.M J) :=
    (normOneSubgroup F (𝓕.M J)).mul_mem (rationalSubgroup_le_normOneSubgroup F (𝓕.M J) hq) hx1
  have h1 := hB a' (q * x) ha' hqx1 kk hkk
  rw [map_mul, mul_assoc, hinvφ q hq, hδ'] at h1
  have hσx := hL (q * x)
  rw [inv_mul_cancel_left] at hσx
  rw [le_div_iff₀ (pow_pos (hσpos x) n)]
  calc _ ≤ ‖φ (map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J) x * kk)‖ *
        (L * adelicLogHeight F (𝓕.M J) (rho.restrict (𝓕.l J ≫ 𝓕.p J)) (q * x)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσpos x).le hσx n) (norm_nonneg _)
    _ = L ^ n * (‖φ (map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J) x * kk)‖ *
        adelicLogHeight F (𝓕.M J) (rho.restrict (𝓕.l J ≫ 𝓕.p J)) (q * x) ^ n) := by ring
    _ ≤ L ^ n * (B * Real.sqrt (siegelModulus F (𝓕.M J) T i ν T₀ j a)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans hL1) n)
    _ = _ := by ring

end Langlands.Global
