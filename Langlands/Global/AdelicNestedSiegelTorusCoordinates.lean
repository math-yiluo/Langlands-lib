import Langlands.Global.AdelicNestedParabolicHalfModulus
import Langlands.Global.AdelicSiegelHalfModulus
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.PositiveTorusProductLifting
import Langlands.Global.RelativeRootChamberLog
import Langlands.Global.AdelicWeakConstantTermChamberExtrapolation

/-! # Siegel torus coordinates on a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {T₀ T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T) (k : T₁ ⟶ fam.T)

local notation "M" => fam.M J
local notation "MG" => fam.l J ≫ fam.p J
local notation "mG" => map F M G MG
local notation "low" => fam.intrinsicStandardFamily J
local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "aM" => positiveMap F M fam.T (fam.torus J) T₁ k
local notation "δG" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "δM" => siegelModulus F M fam.T (fam.torus J) fam.ν T₁ k
local notation "tP(" f "," I ")" => StandardParabolicFamily.torus f I ≫ StandardParabolicFamily.l f I

private theorem halfModulus_bot_map_central_mul
    {Z B : CommGroupScheme (Spec (CommRingCat.of F))} (c : Z ⟶ fam.T) (f : B ⟶ fam.T)
    (hZ : IsSplitComponent (CommGroupScheme.groupHom c ≫ fam.i))
    (hB : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν B f)
    (x : AdelicGroupPoints F Z.toGrp) (b : intrinsicSubgroup F B) :
    fam.halfModulus fam.bot (map F _ _ (tP(fam, fam.bot))
      (map F _ _ (CommGroupScheme.groupHom c) x * map F _ _ (CommGroupScheme.groupHom f) b.val)) =
        (Real.sqrt (siegelModulus F G fam.T fam.i fam.ν B f b) : ℂ) := by
  let : IsAffineHom Z.toGrp.X.hom := hZ.1.1.1.isAffineHom
  let : IsAffine Z.toGrp.X.left := isAffine_of_isAffineHom Z.toGrp.X.hom
  let : Mono (fam.p fam.bot).hom.hom := (fam.isCompatible fam.bot).parabolic.isClosedSubgroup.mono_overHom
  have hcentral : IsCentral ((CommGroupScheme.groupHom c ≫ tP(fam, fam.bot)) ≫ fam.p fam.bot) := by
    simp only [Category.assoc, fam.torus_comp fam.bot]
    exact hZ.1.2
  unfold halfModulus
  rw [map_mul, parameterPower_mul, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
    parameterPower_halfModulus_map_of_isCentral hcentral, one_mul]
  exact fam.halfModulus_bot_eq_siegelSqrt hB b

private theorem halfModulus_torus_product_of_embedding
    (lower : StandardParabolicFamily F M) (L : StandardIndex F M lower.i lower.ν)
    (a : fam.T.toGrp ⟶ lower.P L) (lift : lower.P L ⟶ fam.P fam.bot)
    (hlift : lift ≫ fam.p fam.bot = lower.p L ≫ MG)
    (ha : a ≫ lower.p L = fam.torus J)
    (hδ : ∀ q : AdelicGroupPoints F (lower.P L),
      fam.halfModulus fam.bot (map F _ _ lift q) =
        fam.halfModulus J (map F _ _ (lower.p L ≫ fam.l J) q) * lower.halfModulus L q)
    (s : AdelicGroupPoints F fam.T.toGrp) :
    fam.halfModulus fam.bot (map F _ _ (tP(fam, fam.bot)) s) =
      fam.halfModulus J (map F _ _ (tP(fam, J)) s) * lower.halfModulus L (map F _ _ a s) := by
  have h₁ : a ≫ lift = tP(fam, fam.bot) := by
    let : Mono (fam.p fam.bot).hom.hom := (fam.isCompatible fam.bot).parabolic.isClosedSubgroup.mono_overHom
    let : Mono (fam.p fam.bot) := (Grp.forget _).mono_of_mono_map
      (inferInstance : Mono (fam.p fam.bot).hom.hom)
    apply (cancel_mono (fam.p fam.bot)).mp
    rw [Category.assoc a, hlift, ← Category.assoc a, ha, fam.torus_comp J,
      Category.assoc, fam.torus_comp fam.bot]
  have h₂ : a ≫ lower.p L ≫ fam.l J = tP(fam, J) := by
    rw [← Category.assoc, ha]
  have he := hδ (map F fam.T.toGrp (lower.P L) a s)
  rw [← map_comp_apply_of_hom (p := lift), h₁,
    ← map_comp_apply_of_hom (p := lower.p L ≫ fam.l J), h₂] at he
  exact he

set_option maxHeartbeats 1000000 in
private theorem halfModulus_bot_torus_product (s : AdelicGroupPoints F fam.T.toGrp) :
    fam.halfModulus fam.bot (map F _ _ (tP(fam, fam.bot)) s) =
      fam.halfModulus J (map F _ _ (tP(fam, J)) s) *
        (low).halfModulus (low).bot (map F _ _ (tP(low, (low).bot)) s) := by
  let hbot : fam.bot ≤ J := Set.empty_subset _
  have h : ∃ lift : (low).P (low).bot ⟶ fam.P fam.bot,
    lift ≫ fam.p fam.bot = (low).p (low).bot ≫ MG ∧
      ∀ q : AdelicGroupPoints F ((low).P (low).bot),
        fam.halfModulus fam.bot (map F _ _ lift q) =
          fam.halfModulus J (map F _ _ ((low).p (low).bot ≫ fam.l J) q) * (low).halfModulus (low).bot q :=
    fam.nestedParabolicHalfModulus hbot
  obtain ⟨lift, hlift, hδ⟩ := h
  let a : fam.T.toGrp ⟶ (low).P (low).bot := tP(low, (low).bot)
  have ha : a ≫ (low).p (low).bot = fam.torus J := by
    have he := (low).torus_comp (low).bot
    rw [← Category.assoc] at he
    exact he
  exact fam.halfModulus_torus_product_of_embedding J (low) (low).bot a lift hlift ha hδ s

/-- The ambient central and Siegel torus coordinates admit a decomposition in
the standard Levi, with its chamber inequalities and the exact half-modulus
product. -/
def NestedSiegelTorusCoordinatesStatement : Prop :=
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν T₁ k →
  ∀ (t : ℝ≥0ˣ) (z : AdelicGroupPoints F G), z ∈ RestrictionSplitCentre.canonicalSubgroup F G →
    ∀ a ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν t,
      ∃ zM ∈ RestrictionSplitCentre.canonicalSubgroup F M,
        ∃ b ∈ weakSimpleRootChamber F T₁ fam.T k M (fam.torus J) fam.ν t,
          z * aG a = mG (zM * aM b) ∧
            ‖fam.halfModulus J (map F M (fam.P J) (fam.l J) (zM * aM b))‖ *
              Real.sqrt (δM b) = Real.sqrt (δG a)

set_option maxHeartbeats 1000000 in
theorem nestedSiegelTorusCoordinates : fam.NestedSiegelTorusCoordinatesStatement J j k := by
  intro hG hM t z hz a ha
  have hM' : IsSiegelAlgebraicSetup F M (low).T (low).i (low).ν T₁ k := hM
  have hG' := hG
  have hroots := (fam.intrinsicStandardRootData J).2.2.1
  have hBT := fam.maximalSplit.isSplitSubtorus.1
  obtain ⟨_, _, _, _, _, _, _, _, Z₀, c₀, hc₀, _⟩ := hG
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup hc₀] at hz
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  let s := map F Z₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom c₀) z₀ *
    map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) a.val
  have hs : s ∈ intrinsicSubgroup F fam.T :=
    mul_mem (map_intrinsicSubgroup_le F Z₀ fam.T c₀ ⟨z₀, hz₀, rfl⟩)
      (map_intrinsicSubgroup_le F T₀ fam.T j ⟨a.val, a.property, rfl⟩)
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, hT₁, _⟩, Z₁, c₁, hc₁, hproduct⟩ := hM
  obtain ⟨b, z₁, hfactor⟩ := hasPositiveProductFactorization_of_surjective_product
    F fam.T T₁ Z₁ k c₁ hBT hT₁.isSplitSubtorus.1 hc₁.1.1.1 hproduct ⟨s, hs⟩
  let zM := positivePointMap F M Z₁ (CommGroupScheme.groupHom c₁ ≫ fam.torus J) z₁
  have hzM : zM ∈ RestrictionSplitCentre.canonicalSubgroup F M := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup hc₁]
    exact ⟨z₁.val, z₁.property, rfl⟩
  have hfactor' : s = map F Z₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom c₁) z₁.val *
      map F T₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) b.val := by
    rw [mul_comm]
    exact hfactor.symm
  have he (β : characterLattice fam.T) (hβ : β ∈ simpleRelativeRoots (fam.torus J) fam.ν) :
      characterLog F T₁.toGrp b.val (k ≫ β) = characterLog F T₀.toGrp a.val (j ≫ β) := by
    have hg : β ∈ simpleRelativeRoots fam.i fam.ν := J.property (hroots ▸ hβ)
    have hz₀' := root_restrict_eq_zero_of_isCentral fam.i c₀ hc₀.1.1.1 hc₀.1.2 hg.1.1
    have hz₁' := root_restrict_eq_zero_of_isCentral (fam.torus J) c₁ hc₁.1.1.1 hc₁.1.2 hβ.1.1
    have hn₀ : characterLog F Z₀.toGrp z₀ (c₀ ≫ β) = 0 :=
      (congrArg (fun χ : characterLattice Z₀ => characterLog F Z₀.toGrp z₀ χ) hz₀').trans
        (characterLog F Z₀.toGrp z₀).map_zero
    have hn₁ : characterLog F Z₁.toGrp z₁.val (c₁ ≫ β) = 0 :=
      (congrArg (fun χ : characterLattice Z₁ => characterLog F Z₁.toGrp z₁.val χ) hz₁').trans
        (characterLog F Z₁.toGrp z₁.val).map_zero
    have hlogs := congrArg (fun u => characterLog F fam.T.toGrp u β) hfactor'
    dsimp only [s] at hlogs
    rw [characterLog_mul, characterLog_mul, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      ← characterLog_comp c₀ β z₀, ← characterLog_comp j β a.val,
      ← characterLog_comp c₁ β z₁.val, ← characterLog_comp k β b.val, hn₀, hn₁,
      zero_add, zero_add] at hlogs
    exact hlogs.symm
  have hb : b ∈ weakSimpleRootChamber F T₁ fam.T k M (fam.torus J) fam.ν t := by
    apply (mem_weakSimpleRootChamber_iff_log _ _ _ _ _ _ _ _ _).mpr
    intro β hβ
    rw [he β hβ]
    exact (mem_weakSimpleRootChamber_iff_log _ _ _ _ _ _ _ _ _).mp ha β (J.property (hroots ▸ hβ))
  have hMpoint : map F fam.T.toGrp M (fam.torus J) s = zM * aM b := by
    conv_lhs => rw [hfactor', map_mul]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom]
    rfl
  refine ⟨zM, hzM, b, hb, ?_, ?_⟩
  · change map F Z₀.toGrp G (CommGroupScheme.groupHom c₀ ≫ fam.i) z₀ * aG a =
      map F M G MG (zM * aM b)
    rw [← hMpoint, ← map_comp_apply_of_hom, fam.torus_comp J]
    dsimp only [s]
    rw [map_mul, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom]
    rfl
  · have hGδ := fam.halfModulus_bot_map_central_mul c₀ j hc₀ hG' z₀ a
    have hMδ := (low).halfModulus_bot_map_central_mul c₁ k hc₁ hM' z₁.val b
    have hδ := fam.halfModulus_bot_torus_product J s
    have hq : map F _ _ (tP(fam, J)) s = map F M _ (fam.l J) (zM * aM b) := by
      rw [map_comp_apply_of_hom, hMpoint]
    rw [hq] at hδ
    change fam.halfModulus fam.bot (map F _ _ (tP(fam, fam.bot)) s) = _ at hGδ
    rw [hGδ] at hδ
    have hMδ' : (low).halfModulus (low).bot (map F _ _ (tP(low, (low).bot)) s) =
        (Real.sqrt (δM b) : ℂ) := by
      rw [hfactor']
      exact hMδ
    rw [hMδ'] at hδ
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      using (congrArg norm hδ).symm

end Langlands.Global.StandardParabolicFamily
