import Langlands.Global.AdelicFullSourceIntertwiningExpansion
import Langlands.Global.AdelicFullSourceRelativeShift
import Langlands.Global.AdelicBruhatIntrinsicRegularity
import Langlands.Analysis.Meromorphic.SurjectiveParameterPullback

/-! # The continued finite sum of the full-source relative Eisenstein terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic AdelicSiegelFactors PositiveRealTorus
  Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  [Fintype (relativeWeylGroup fam.i)]
  (b : fam.StandardBruhatConstantTermData I J) {K : Subgroup (AdelicGroupPoints F G)}
  (hKI : IsIwasawaCompact (fam.p I) K)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

private local instance : ∀ L, Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  fun L => (fam.rootPresentation L).mono_groupHom_f

local notation "r" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.1.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "RealParam" => RealCharacterParameter F (fam.P I)
local notation "GA" => AdelicGroupPoints F G
local notation "Fun" => GA → ℂ
local notation "calc" => adelicDifferentialCommutator_of_smooth F G hsmooth
set_option quotPrecheck false in
local notation "rel(" w ")" => NestedLeviParabolic.relativeEisensteinSeries (b.piece w).target
local notation "Proper" => {w : b.Index // b.sourceIndex w ≠ I}

omit [Fintype (relativeWeylGroup fam.i)] in
private theorem summand_eq_sum_relative
    (w : b.FullSourceIndex) (φ : Fun) (lam : Param) {k : ℕ} (ψ : Fin k → Fun)
    (c : Fin k → ℂ)
    (hval : ∀ g, b.normalizedIntertwiningValue hKmin w.val φ lam g = ∑ i, c i * ψ i g)
    (hsum : ∀ i, (b.piece w.val).target.HasSummableRelativeSeries
      ((b.targetIwasawa hKmin w.val).parameterTwist (ψ i) (b.transportedParameter w.val lam)))
    (g : GA) :
    b.summand hKmin w.val φ lam g = ∑ i, c i *
      rel(w.val) ((b.targetIwasawa hKmin w.val).parameterTwist (ψ i)
        (b.transportedParameter w.val lam)) g := by
  let hK := b.targetIwasawa hKmin w.val
  let mu := b.transportedParameter w.val lam
  have he (x : GA) : b.intertwiningValue hKmin w.val φ lam x =
      ∑ i, c i * hK.parameterTwist (ψ i) mu x := by
    rw [← b.parameterTwist_normalizedIntertwiningValue hKmin w.val φ lam x]
    simp only [IsIwasawaCompact.parameterTwist, hval, Finset.sum_mul, mul_assoc]
    rfl
  unfold summand NestedLeviParabolic.relativeEisensteinSeries
  simp_rw [he]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
    rfl
  · exact fun i _ => (hsum i g).mul_left _

omit [Fintype (relativeWeylGroup fam.i)] in
/-- A finite common bound from bounds of each relative continuation on the
given compact set of imaginary parameters. -/
private theorem exists_common_siegelBound {X : Type} [Fintype X]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam) (C : Set (Fin n → ℝ))
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
    (t : ℝ≥0ˣ) (Ω : Set GA) (S : X → Param → Fun)
    (h : ∀ q, ∃ m B, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∀ a ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν t, ∀ w ∈ Ω,
        let g := z * positiveMap F G fam.T fam.i T₀ j a * w
        ‖S q (imaginaryParameter F (fam.P I) (e x)) g‖ ≤
          B * Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) * adelicLogHeight F G rho g ^ m) :
    ∃ (m : ℕ) (B : ℝ), ∀ q, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∀ a ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν t, ∀ w ∈ Ω,
        let g := z * positiveMap F G fam.T fam.i T₀ j a * w
        ‖S q (imaginaryParameter F (fam.P I) (e x)) g‖ ≤
          B * Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) * adelicLogHeight F G rho g ^ m := by
  choose m B hB using h
  refine ⟨∑ q, m q, ∑ q, |B q|, fun q x hx z hz a ha w hw => ?_⟩
  let g := z * positiveMap F G fam.T fam.i T₀ j a * w
  have hσ := one_le_adelicLogHeight rho g
  have hm : m q ≤ ∑ i, m i := Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ q)
  have hB' : |B q| ≤ ∑ i, |B i| :=
    Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
  exact (hB q x hx z hz a ha w hw).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hB') (Real.sqrt_nonneg _))
      (pow_le_pow_right₀ hσ hm) (pow_nonneg (zero_le_one.trans hσ) _)
      (mul_nonneg ((abs_nonneg _).trans hB') (Real.sqrt_nonneg _)))

set_option maxHeartbeats 1700000 in
/-- The full-source Bruhat cells yield a finite continued relative family on a
common imaginary-axis domain and a common Siegel bound. On the source regular
chamber its complement in the constant term is the sum of the proper-source
Bruhat cells. -/
def FullSourceRelativeExpansionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → EisensteinImaginaryContinuationStatement →
  EisensteinUniformTemperednessStatement →
  ∀ (_ : IsMaximalCompactSubgroup F G K),
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    IsClosedSubgroup rho →
    ∀ (φ : Fun), IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth calc
      (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ (E : Param → Fun) (DE : Set Param),
      Set.range (imaginaryParameter F (fam.P I)) ⊆ DE →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
      (∃ R, ∀ lam, (r).IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam) →
      ∃ (k : ℕ) (cell : Fin k → b.FullSourceIndex) (ψ : Fin k → Fun)
        (c : Fin k → Param → ℂ) (S : Fin k → Param → Fun) (D : Set Param),
        D ⊆ DE ∧ (Set.range (imaginaryParameter F (fam.P I)) ⊆ D) ∧
        IsOpenDenseInCoordinates D ∧
        (∀ q, IsMeromorphicInCoordinatesOn (c q) D) ∧
        (∀ q g, IsMeromorphicInCoordinatesOn (fun lam => S q lam g) D) ∧
        (∃ R, ∀ lam, (r).IsRegularParameter hA hT R lam →
          (∀ q, S q lam = relativeEisensteinSeries (b.piece (cell q).val).target.inclusion (fam.p J)
            (b.targetIwasawa hKmin (cell q).val) (ψ q) (b.transportedParameter (cell q).val lam)) ∧
          fam.constantTerm J (E lam) - (fun g => ∑ q, c q lam * S q lam g) =
            ∑ w : Proper, b.summand hKmin w.val φ lam) ∧
        ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam) (C : Set (Fin n → ℝ)), IsCompact C →
          ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
            IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
            ∀ (t : ℝ≥0ˣ) (Ω : Set GA), IsCompact Ω →
              ∃ (m : ℕ) (B : ℝ), ∀ q, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
                ∀ a ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν t, ∀ w ∈ Ω,
                  let g := z * positiveMap F G fam.T fam.i T₀ j a * w
                  ‖S q (imaginaryParameter F (fam.P I) (e x)) g‖ ≤
                    B * Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) * adelicLogHeight F G rho g ^ m

set_option maxHeartbeats 5600000 in
theorem fullSourceRelativeExpansion :
    b.FullSourceRelativeExpansionStatement hKI hKmin rho hsmooth := by
  classical
  intro hExpansion hcont htemp hKmax hKLevi hrho φ hφ E DE hDEimg hE hEreg
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  let : FiniteDimensional ℂ Param := (hE 1).1
  have hKbot : IsIwasawaCompact (fam.p fam.bot) K := by
    have he : fam.indexOfSimpleRoots ∅ = fam.bot := Subtype.ext (by
      simp [indexOfSimpleRoots, rootSet, bot])
    rw [← he]
    exact hKmin
  have hexp := b.fullSourceIntertwiningExpansion hKI hKmin rho hsmooth (r) hA hT hExpansion hKmax hrho φ hφ
  choose k ψ c DC hψ hDCimg hDC R₀ hR₀ using hexp
  let X := Σ w : b.FullSourceIndex, Fin (k w)
  have hrel (q : X) := ((b.piece q.1.val).target.intrinsicRelativeEisenstein (b.targetIndex_le q.1.val)
    (b.targetIwasawa hKmin q.1.val) rho hsmooth hcont htemp hKbot hKmax hKLevi hrho (ψ q.1 q.2) (hψ q.1 q.2))
  choose S₀ DS hDSimg hDS hSreg hSbound using hrel
  let S (q : X) (lam : Param) : Fun := S₀ q (b.transportedParameter q.1.val lam)
  let Dq (q : X) := b.transportedParameter q.1.val ⁻¹' DS q
  have hS (q : X) (g : GA) : IsMeromorphicInCoordinatesOn (fun lam => S q lam g) (Dq q) :=
    surjectiveMeromorphicParameterPullback Param _ (b.transportedParameter q.1.val)
      (b.transportedParameter_bijective q.1).surjective _ _ (hDS q g)
  have hDq (q : X) : Set.range (imaginaryParameter F (fam.P I)) ⊆ Dq q := by
    rintro _ ⟨y, rfl⟩
    change b.transportedParameter q.1.val (imaginaryParameter F (fam.P I) y) ∈ DS q
    rw [b.transportedParameter_imaginary]
    exact hDSimg q ⟨_, rfl⟩
  let D := (DE ∩ ⋂ q : X, DC q.1) ∩ ⋂ q : X, Dq q
  have hD : IsOpenDenseInCoordinates D :=
    ((hE 1).isOpenDenseInCoordinates.inter
      (isOpenDenseInCoordinates_iInter_of_finite fun q : X => (hDC q.1 q.2).isOpenDenseInCoordinates)).inter
      (isOpenDenseInCoordinates_iInter_of_finite fun q : X => (hS q 1).isOpenDenseInCoordinates)
  have hDi : Set.range (imaginaryParameter F (fam.P I)) ⊆ D := fun lam hlam =>
    ⟨⟨hDEimg hlam, Set.mem_iInter.mpr fun q => hDCimg q.1 hlam⟩,
      Set.mem_iInter.mpr fun q => hDq q hlam⟩
  let ei := (Fintype.equivFin X).symm
  let n := Fintype.card X
  refine ⟨n, fun q => (ei q).1, fun q => ψ (ei q).1 (ei q).2, fun q => c (ei q).1 (ei q).2,
    fun q => S (ei q), D, fun _ hx => hx.1.1, hDi, hD,
    (fun q => (hDC _ _).congr_mono hD (fun _ hx => Set.mem_iInter.mp hx.1.2 (ei q)) (fun _ _ => rfl)),
    (fun q g => (hS _ g).congr_mono hD (fun _ hx => Set.mem_iInter.mp hx.2 (ei q)) (fun _ _ => rfl)), ?_, ?_⟩
  · obtain ⟨RE, hRE⟩ := hEreg
    obtain ⟨RCT, hRCT⟩ := fam.standardBruhatConstantTerm b hKI hKmin (r) hA hT rho hsmooth hKmax hrho φ hφ.1
    have hreg₀ (q : X) := hSreg q
    choose RT hRT using hreg₀
    have hreg₁ (q : X) := b.bruhatIntrinsicRegularity q.1.val (RT q)
    choose R₁ hR₁ using hreg₁
    let R := max (max RE RCT) (max (∑ w, max 0 (R₀ w)) (∑ q, max 0 (R₁ q)))
    have h₀ (w : b.FullSourceIndex) : R₀ w ≤ R :=
      (le_max_right 0 _).trans ((Finset.single_le_sum (f := fun w => max 0 (R₀ w))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ w)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    have h₁ (q : X) : R₁ q ≤ R :=
      (le_max_right 0 _).trans ((Finset.single_le_sum (f := fun q => max 0 (R₁ q))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ q)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
    refine ⟨R, fun lam hlam => ?_⟩
    have hcase (q : X) := hRT q (b.transportedParameter q.1.val lam)
      (hR₁ q lam (isRegularParameter_mono (r) hA hT (h₁ q) hlam))
    refine ⟨fun q => (hcase (ei q)).1, ?_⟩
    funext g
    have hfull (w : b.FullSourceIndex) : b.summand hKmin w.val φ lam g =
        ∑ i, c w i lam * S ⟨w, i⟩ lam g := by
      rw [b.summand_eq_sum_relative hKmin w φ lam (ψ w) (fun i => c w i lam)
        (hR₀ w lam (isRegularParameter_mono (r) hA hT (h₀ w) hlam)) (fun i => (hcase ⟨w, i⟩).2) g]
      exact Finset.sum_congr rfl (fun i _ => congrArg (c w i lam * ·) (congrFun (hcase ⟨w, i⟩).1 g).symm)
    have hsplit : (∑ w : b.FullSourceIndex, b.summand hKmin w.val φ lam g) +
        (∑ w : Proper, b.summand hKmin w.val φ lam g) =
          ∑ w : b.Index, b.summand hKmin w φ lam g := by
      rw [Subsingleton.elim b.instFintypeFullSourceIndex (Subtype.fintype (fun w => b.sourceIndex w = I))]
      exact Fintype.sum_subtype_add_sum_subtype (fun w => b.sourceIndex w = I)
        (fun w => b.summand hKmin w φ lam g)
    have hflat : (∑ i : Fin n, c (ei i).1 (ei i).2 lam * S (ei i) lam g) =
        ∑ q : X, c q.1 q.2 lam * S q lam g :=
      Fintype.sum_equiv ei _ _ (fun _ => rfl)
    have hRE' : RE ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hRCT' : RCT ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    simp only [Pi.sub_apply, Finset.sum_apply]
    change fam.constantTerm J (E lam) g - (∑ i : Fin n, c (ei i).1 (ei i).2 lam * S (ei i) lam g) =
      ∑ w : Proper, b.summand hKmin w.val φ lam g
    rw [hflat, hRE lam (isRegularParameter_mono (r) hA hT hRE' hlam),
      (hRCT lam (isRegularParameter_mono (r) hA hT hRCT' hlam)).2.2, Finset.sum_apply,
      ← hsplit, Fintype.sum_sigma]
    simp_rw [hfull]
    abel
  · intro nn e C hC T₀ j hsetup t Ω hΩ
    obtain ⟨m, B, hB⟩ := exists_common_siegelBound rho e C j t Ω S (fun q => by
      let f := (b.transportedRealParameter q.1.val).comp e.toLinearMap
      simpa only [S, f, LinearMap.comp_apply, LinearEquiv.coe_coe, b.transportedParameter_imaginary]
        using hSbound q f C hC T₀ j hsetup t Ω hΩ)
    exact ⟨m, B, fun q => hB (ei q)⟩

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
