import Langlands.Covering.CentralCoverCuspidalNormOneSeparation
import Langlands.Covering.CentralCoverProperEisensteinTestVanishing
import Langlands.Global.CuspidalTestExpansion.ProperPiece

/-! # Cuspidal pairings with proper covering Bruhat pieces -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open StandardParabolicFamily
open Langlands.Automorphic.GroupSchemeFunctions (adelicDifferentialCommutator_of_smooth)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J₁ J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam J₁ J)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

local notation "M" => fam.M J
local notation "q" => (fam.l J ≫ fam.p J)
local notation "ι" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G q)
local notation "EM" => CoverPullback π ι
local notation "πM" => coverPullbackProjection π ι
local notation "σM" => coverPullbackRationalLift q hσ
local notation "liftM" => isRationalLift_coverPullback q hσ
local notation "aM" => coverPullbackToAmbient π ι
local notation "p₁" => (t.inclusion ≫ fam.p J)
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "CosetsM" => EisensteinConstantTerm.AmbientCosets ΓM (parabolicRationalNormOneSubgroup t.p)
local notation "Cosets" => RelativeRationalCosets F p₁ (fam.p J)

set_option maxHeartbeats 1500000 in
omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The linear transport of parabolic cosets also transports a sum of
covering translates through the compatible rational lifts. -/
theorem coverTsum_innerAmbientCosets_eq {Z : Type w} [AddCommMonoid Z] [TopologicalSpace Z]
    [IsAffine t.P.X.left] [LocallyOfFiniteType t.P.X.hom] [IsClosedImmersion t.p.hom.hom.left]
    (f : E → Z) (hf : ∀ a : AdelicGroupPoints.rationalSubgroup F G, a.val ∈ rationalImage F p₁ →
      ∀ y, f (σ a * y) = f y) (y : E) :
    (∑' c : CosetsM, f (aM ((coverNormOneRationalLift liftM c.out).val) * y)) =
      ∑' c : Cosets, f (rationalImageLift (fam.p J) σ c.out * y) := by
  classical
  let g (x : AdelicGroupPoints F G) :=
    if hx : x ∈ AdelicGroupPoints.rationalSubgroup F G then f (σ ⟨x, hx⟩ * y) else 0
  have hg (a) (ha : a ∈ rationalImage F p₁) (x) : g (a * x) = g x := by
    have haG := rationalImage_le_rationalSubgroup p₁ ha
    by_cases hx : x ∈ AdelicGroupPoints.rationalSubgroup F G
    · have hax := mul_mem haG hx
      simp only [g, dite_eq_left hax, dite_eq_left hx]
      rw [
        show (⟨a * x, hax⟩ : AdelicGroupPoints.rationalSubgroup F G) = ⟨a, haG⟩ * ⟨x, hx⟩ from rfl,
        map_mul, mul_assoc, hf ⟨a, haG⟩ ha]
    · have hax : a * x ∉ AdelicGroupPoints.rationalSubgroup F G := by
        intro h
        exact hx (by simpa only [inv_mul_cancel_left] using mul_mem (inv_mem haG) h)
      simp only [g, dite_eq_right hax, dite_eq_right hx]
  have hL (c : CosetsM) :
      g ((AdelicGroupPoints.map F M G q) c.out.val.val * 1) =
        f (aM ((coverNormOneRationalLift liftM c.out).val) * y) := by
    rw [mul_one]
    let m := rationalNormOneSubgroupInclusion F M c.out
    have hm : ι m.val ∈ AdelicGroupPoints.rationalSubgroup F G :=
      (coverPullbackRationalMap q m).property
    change (if h : ι m.val ∈ AdelicGroupPoints.rationalSubgroup F G then f (σ ⟨ι m.val, h⟩ * y) else 0) =
      f (aM (σM m) * y)
    rw [dite_eq_left hm, coverPullbackToAmbient_rationalLift]
    rfl
  have hR (c : Cosets) : g (c.out.val * 1) = f (rationalImageLift (fam.p J) σ c.out * y) := by
    rw [mul_one]
    simp only [g, dite_eq_left (rationalImage_le_rationalSubgroup _ c.out.property)]
    rfl
  simpa only [hL, hR] using t.tsum_ambientCosets_eq g hg 1

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (jV : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J₁ ≫ t.inclusion ≫ fam.p J)) →* E)
  (hjV : IsUnipotentLift π σ _ jV)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM

set_option maxHeartbeats 1500000 in
/-- A series from a proper Bruhat target pairs to zero with every intrinsic
cuspidal automorphic test on the covering Levi. This applies when the inner
integral is continuous and invariant under the smaller lifted rational
parabolic and radical, with an absolute polynomial bound on the outer sum. -/
def CoverProperBruhatPairingStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hjV
  have := hN
  J₁ < J →
    ∀ f : E → ℂ, Continuous f →
      (∀ a : AdelicGroupPoints.rationalSubgroup F G, a.val ∈ rationalImage F p₁ →
        ∀ x, f (σ a * x) = f x) →
      (∀ n x, f (jV n * x) = f x) →
      ∀ (C D : ℝ), 0 ≤ C → 0 ≤ D →
        (∀ x, (∑' c : Cosets, ‖f (rationalImageLift (fam.p J) σ c.out * x)‖ₑ) ≤
          ENNReal.ofReal (C * adelicHeight F G rho (π x) ^ D)) →
        ∀ (H : Subgroup (InfiniteAdelicGroupPoints F M)), CompactIwasawa.IsMaximalCompact H →
        ∀ ψ : EM → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
          (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) πM (σM).range H
          (rho.restrict q) ψ →
          IsCoverCuspidal πM σM ψ →
          ∀ y : E,
          let series x := ∑' c : Cosets, f (rationalImageLift (fam.p J) σ c.out * x)
          let pair : CoverNormOneRationalQuotient liftM → ℂ :=
            coverNormOnePairingIntegrand liftM (coverPullbackRestriction (π := π) q y series) ψ 1
          let μM := coverNormOneQuotientMeasure (coverPullback q hπ) liftM
          Integrable pair μM ∧ (∫ x, pair x ∂μM) = 0

set_option maxHeartbeats 1500000 in
theorem coverProperBruhatPairing : CoverProperBruhatPairingStatement t hπ hσ rho hN jV hjV := by
  classical
  intro hlt f hf hRat hRad C D hC hD hAbs H hH ψ hψ hCusp y series pair μM
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let : Smooth (fam.M J).X.hom := hM.smooth
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  let : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
  let : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
  let : LocallyOfFiniteType t.P.X.hom := by rw [← Over.w t.p.hom.hom]; infer_instance
  let : IsClosedImmersion t.l.hom.hom.left := t.levi.isClosedSubgroup
  let : IsAffine t.M.X.left := isAffine_of_isAffineHom t.l.hom.hom.left
  let : LocallyOfFiniteType t.M.X.hom := by rw [← Over.w t.l.hom.hom]; infer_instance
  let : IsClosedImmersion t.iU.hom.hom.left := t.unipotentRadical.1.isClosedSubgroup
  let : IsAffine t.U.X.left := isAffine_of_isAffineHom t.iU.hom.hom.left
  let : LocallyOfFiniteType t.U.X.hom := by rw [← Over.w t.iU.hom.hom]; infer_instance
  let hClosed : IsClosedSubgroup (t.iU ≫ t.p) :=
    t.unipotentRadical.1.isClosedSubgroup.comp t.parabolic.isClosedSubgroup
  let : IsClosedImmersion (t.iU ≫ t.p).hom.hom.left := hClosed
  let hπM := coverPullback q hπ
  let fM (m : EM) := f (aM m * y)
  have hfM : Continuous fM := hf.comp ((continuous_coverPullbackToAmbient π ι).mul continuous_const)
  let U₀ := AdelicSubgroupPoints.adelicPoints F M (SubgroupFunctor.range (t.iU ≫ t.p))
  obtain ⟨j₀, hj₀, _⟩ := coverUnipotentLift F M t.U (t.iU ≫ t.p) hClosed
    t.unipotentRadical.1.isUnipotent inferInstance EM πM σM hπM liftM
  let intoRadical : U₀ →* AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (fam.iU J₁ ≫ t.inclusion ≫ fam.p J)) :=
    { toFun := fun u => ⟨ι u.val,
        t.radical_map_mem u.val (adelicPoints_range_le_parabolicUnipotentImage F t.p t.iU u.property)⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun u v => Subtype.ext (map_mul ι u.val v.val) }
  have hJ (u : U₀) : aM (j₀ u) = jV (intoRadical u) := by
    let : Finite π.ker := hπ.finite_ker.to_subtype
    have he := hπ.eq_of_comp_eq_of_power_surjective
      (pow_surjective_adelicImage_of_isUnipotent (t.iU ≫ t.p) t.unipotentRadical.1.isUnipotent
        inferInstance _ Nat.card_pos)
      (j₁ := (aM).comp j₀) (j₂ := jV.comp intoRadical) (by
        apply MonoidHom.ext
        intro u
        change π (aM (j₀ u)) = π (jV (intoRadical u))
        rw [coverPullback_commutes, hj₀.lift, hjV.lift]
        rfl)
    exact DFunLike.congr_fun he u
  have hFU (u : U₀) (x : EM) : fM (j₀ u * x) = fM x := by
    change f (aM (j₀ u * x) * y) = f (aM x * y)
    rw [map_mul, mul_assoc, hJ u, hRad]
  have hFR (r : AdelicGroupPoints.rationalSubgroup F M) (hr : r.val ∈ rationalImage F t.p) (x : EM) :
      fM (σM r * x) = fM x := by
    obtain ⟨r₀, hr₀⟩ := r.property
    have hrq : ι r.val ∈ rationalImage F p₁ := by
      change (AdelicGroupPoints.map F M G q) r.val ∈ rationalImage F p₁
      rw [show r.val = rational F M r₀ from hr₀.symm, t.leviRational_mem_iff]
      exact hr₀ ▸ hr
    change f (aM (σM r * x) * y) = f (aM x * y)
    rw [map_mul, mul_assoc, coverPullbackToAmbient_rationalLift]
    exact hRat _ hrq _
  have hCT : coverSubgroupConstantTerm (t.iU ≫ t.p) j₀ ψ = 0 :=
    hCusp t.P t.U t.p t.iU t.parabolic t.unipotentRadical (t.proper hlt) j₀ hj₀
  let height := adelicHeight F G rho
  have hkey (m : coverNormOneSubgroup πM) :
      (∑' c : CosetsM, fM ((coverNormOneRationalLift liftM c.out) * m).val) = series (aM m.val * y) := by
    change _ = ∑' c : Cosets, f (rationalImageLift (fam.p J) σ c.out * (aM m.val * y))
    rw [← coverTsum_innerAmbientCosets_eq t hσ f hRat]
    refine tsum_congr fun c => ?_
    change f (aM ((coverNormOneRationalLift liftM c.out).val * m.val) * y) = _
    rw [map_mul, mul_assoc]
  have hkeyAbs (m : coverNormOneSubgroup πM) :
      (∑' c : CosetsM, ‖fM ((coverNormOneRationalLift liftM c.out) * m).val‖ₑ) =
      ∑' c : Cosets, ‖f (rationalImageLift (fam.p J) σ c.out * (aM m.val * y))‖ₑ := by
    rw [← coverTsum_innerAmbientCosets_eq t hσ (fun x => ‖f x‖ₑ) (fun a ha x => by rw [hRat a ha x])]
    refine tsum_congr fun c => ?_
    change ‖f (aM ((coverNormOneRationalLift liftM c.out).val * m.val) * y)‖ₑ = _
    rw [map_mul, mul_assoc]
  obtain ⟨famM, liftsM, S, hS, hrapid⟩ := coverAutomorphicCuspidalRapidDecay hπM liftM
    (fam.leviSmooth J) (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) (rho.restrict q) hM hN
  obtain ⟨n, hn⟩ := exists_nat_ge D
  obtain ⟨B, hB, hDecay⟩ := hrapid H hH ψ hψ (hCusp.isCuspidalAlong_top hπM liftM famM liftsM) n
  have hbound : ∃ B₀ : ℝ≥0∞, B₀ ≠ ∞ ∧ ∀ x : CoverNormOneRationalQuotient liftM,
      ∃ m : coverNormOneSubgroup πM, LeftCosetSpace.mk (coverNormOneRationalLift liftM).range m = x ∧
        coverProperEisensteinTestAbsoluteSum liftM t.p fM ψ m ≤ B₀ := by
    refine ⟨ENNReal.ofReal (C * height (π y) ^ D * B), ENNReal.ofReal_ne_top, ?_⟩
    intro x
    obtain ⟨m, rfl⟩ := LeftCosetSpace.mk_surjective _ x
    obtain ⟨r, hr⟩ := hS m
    let z := coverNormOneRationalLift liftM r * m
    let rationalTranslate : (coverNormOneRationalLift liftM).range := ⟨_, ⟨r, rfl⟩⟩
    refine ⟨z, LeftCosetSpace.mk_subgroup_mul _ rationalTranslate m, ?_⟩
    unfold coverProperEisensteinTestAbsoluteSum
    simp_rw [enorm_mul]
    rw [ENNReal.tsum_mul_right, hkeyAbs z]
    have hz : height (π (aM z.val)) = adelicHeight F M (rho.restrict q) (πM z.val) := by
      rw [coverPullback_commutes]
      rfl
    have h₁ (x : AdelicGroupPoints F G) := one_le_adelicHeight F G rho hN x
    have h₀ (x : AdelicGroupPoints F G) := zero_le_one.trans (h₁ x)
    have hmul : height (π (aM z.val * y)) ^ D ≤ height (π (aM z.val)) ^ D * height (π y) ^ D := by
      rw [← Real.mul_rpow (h₀ _) (h₀ _), map_mul]
      exact Real.rpow_le_rpow (h₀ _) (adelicHeight_mul_le F G rho hN _ _) hD
    have hdec : height (π (aM z.val)) ^ D * ‖ψ z.val‖ ≤ B := by
      have hPower : height (π (aM z.val)) ^ D ≤ height (π (aM z.val)) ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (h₁ _) hn
      refine (mul_le_mul_of_nonneg_right hPower (norm_nonneg _)).trans ?_
      rw [hz, mul_comm]
      exact hDecay z.val hr
    have hnψ : ‖starRingEnd ℂ (ψ z.val)‖ₑ = ENNReal.ofReal ‖ψ z.val‖ := by rw [← ofReal_norm, Complex.norm_conj]
    rw [hnψ]
    refine (mul_le_mul_of_nonneg_right (hAbs _) (zero_le : 0 ≤ ENNReal.ofReal ‖ψ z.val‖)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (h₀ _) _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      C * height (π (aM z.val * y)) ^ D * ‖ψ z.val‖ ≤
          C * (height (π (aM z.val)) ^ D * height (π y) ^ D) * ‖ψ z.val‖ := by gcongr
      _ = C * height (π y) ^ D * (height (π (aM z.val)) ^ D * ‖ψ z.val‖) := by ring
      _ ≤ C * height (π y) ^ D * B :=
        mul_le_mul_of_nonneg_left hdec (mul_nonneg hC (Real.rpow_nonneg (h₀ _) _))
  have hFinG := connectedReductiveFiniteVolume F M hM
  have hFinP := normOneRationalQuotientFiniteVolume F t.P t.parabolic.smooth t.levi.connectedSpace
  have hFinL := connectedReductiveFiniteVolume F t.M t.levi.isConnectedReductive
  have h := coverProperEisensteinTestVanishing hπM liftM t.p t.l t.iU j₀ hj₀ hM t.unipotentRadical
    t.leviSplit hFinG hFinP hFinL fM ψ hfM hψ.2.1.1 hFR hFU hψ.1 hCT hbound
  have hp : pair = fun x : CoverNormOneRationalQuotient liftM => coverProperEisensteinTestSum liftM t.p fM ψ x.out := by
    funext x
    simp only [pair, coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one,
      coverProperEisensteinTestSum, hkey]
    rfl
  rw [hp]
  exact h

end Langlands.Covering.CentralCover
