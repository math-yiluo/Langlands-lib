import Langlands.Global.AdelicParabolicSliceAutomorphyReductionStatement
import Langlands.Global.AdelicParameterTwistAutomorphy
import Langlands.Global.AdelicNormalizedLeviSliceBasis
import Langlands.Global.AdelicLeviFibreSmoothingGrowth
import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicCuspidalProjectionExistenceReduction
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicSquareIntegrableHeightExpansion
import Langlands.Global.AdelicRepresentationHeightDominationProof
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.InfiniteAdelicRestrictionSmooth
import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemeCharacterTwistEnveloping
import Langlands.Automorphic.GroupSchemePlotSmoothRightCovariance

/-! # The slice criterion for automorphy, from smoothness along an Iwasawa subgroup: proof

`parabolicSliceAutomorphyCriterionReduction` proves
`ParabolicSliceAutomorphyCriterionReductionStatement`: `IwasawaFiniteSmoothnessStatement`
implies `ParabolicSliceAutomorphyCriterionStatement` (Mœglin–Waldspurger I.2.17, "if"
direction). -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InfiniteAdelicGroupPoints
  RepresentationGrowth

namespace ParabolicSliceAutomorphy

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "ι" => map F (fam.M J) G (fam.l J ≫ fam.p J)
local notation "ιU" => map F (fam.U J) G (fam.iU J ≫ fam.p J)

/-- A point of `P_J(𝔸)` is a point of `U_J(𝔸)` times the point of `M_J(𝔸)` given by the Levi
projection. -/
theorem exists_map_eq_radical_mul_leviProjection (q : AdelicGroupPoints F (fam.P J)) :
    ∃ u : AdelicGroupPoints F (fam.U J),
      map F (fam.P J) G (fam.p J) q = ιU u * ι (fam.leviProjection J q) := by
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  let u : AdelicGroupPoints F (fam.U J) := radicalComponent (fam.l J) (fam.iU J) q⁻¹
  let m : AdelicGroupPoints F (fam.M J) := leviComponent (fam.l J) (fam.iU J) q⁻¹
  have he : map F (fam.M J) (fam.P J) (fam.l J) m * map F (fam.U J) (fam.P J) (fam.iU J) u = q⁻¹ :=
    leviComponent_mul_radicalComponent (fam.l J) (fam.iU J) q⁻¹
  have hq : q = map F (fam.U J) (fam.P J) (fam.iU J) u⁻¹ * map F (fam.M J) (fam.P J) (fam.l J) m⁻¹ := by
    simpa only [mul_inv_rev, map_inv, inv_inv] using (congrArg Inv.inv he).symm
  have hπ : fam.leviProjection J q = m⁻¹ := by
    rw [hq, map_mul, fam.leviProjection_radical, fam.leviProjection_levi, one_mul]
  refine ⟨u⁻¹, ?_⟩
  rw [hπ]
  conv_lhs => rw [hq]
  rw [map_mul, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom]

/-- Conjugation by a point of `P_J(𝔸)` preserves `U_J(𝔸)`. -/
theorem exists_map_mul_radical_eq (q : AdelicGroupPoints F (fam.P J))
    (u : AdelicGroupPoints F (fam.U J)) :
    ∃ v : AdelicGroupPoints F (fam.U J),
      map F (fam.P J) G (fam.p J) q * ιU u = ιU v * map F (fam.P J) G (fam.p J) q := by
  let X := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Adeles F)))
  have hnormal : q * map F (fam.U J) (fam.P J) (fam.iU J) u * q⁻¹ ∈
      (SubgroupFunctor.range (fam.iU J)).carrier X :=
    (fam.isUnipotentRadical J).1.isNormal X q _ (Subgroup.mem_top _) ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hnormal
  change map F (fam.U J) (fam.P J) (fam.iU J) v = q * map F (fam.U J) (fam.P J) (fam.iU J) u * q⁻¹
    at hv
  refine ⟨v, ?_⟩
  rw [map_comp_apply_of_hom, map_comp_apply_of_hom, hv, map_mul, map_mul, map_inv]
  group

/-- Every point of `G(𝔸)` is `u m k` with `u ∈ U_J(𝔸)`, `m ∈ M_J(𝔸)` and `k ∈ K`. -/
theorem exists_radical_levi_compact {K : Subgroup (AdelicGroupPoints F G)}
    (hKJ : IsIwasawaCompact (fam.p J) K) (g : AdelicGroupPoints F G) :
    ∃ (u : AdelicGroupPoints F (fam.U J)) (m : AdelicGroupPoints F (fam.M J)) (k : K),
      g = ιU u * (ι m * k.val) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  obtain ⟨q, k, hk, rfl⟩ := hKJ.exists_eq g
  obtain ⟨u, hu⟩ := exists_map_eq_radical_mul_leviProjection fam J q
  exact ⟨u, fam.leviProjection J q, ⟨k, hk⟩, by rw [hu, mul_assoc]⟩

variable {fam J} [IsClosedImmersion (fam.p J).hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}

/-- The twist of `f` by `m_{P_J}^{-ρ}` takes the value `δ_{P_J}(m)^{-1/2} f(m k)` at `m k`. -/
theorem parameterTwist_levi_mul (hKJ : IsIwasawaCompact (fam.p J) K)
    (f : AdelicGroupPoints F G → ℂ) (m : AdelicGroupPoints F (fam.M J))
    {k : AdelicGroupPoints F G} (hk : k ∈ K) :
    hKJ.parameterTwist f (-halfModulusParameter F (fam.P J)) (ι m * k) =
      normalizedLeviValue (fam.p J) (fam.l J) f m k := by
  rw [IsIwasawaCompact.parameterTwist, hKJ.heightPower_mul_right _ _ hk, normalizedLeviValue,
    map_comp_apply_of_hom, IsIwasawaCompact.heightPower, hKJ.height_map, mul_comm]
  rfl

omit [IsClosedImmersion (fam.p J).hom.hom.left] in
/-- Conjugation by a point of `M_J(𝔸)` preserves `U_J(𝔸)`. -/
theorem exists_levi_mul_radical_eq (m : AdelicGroupPoints F (fam.M J))
    (u : AdelicGroupPoints F (fam.U J)) :
    ∃ v : AdelicGroupPoints F (fam.U J), ι m * ιU u = ιU v * ι m := by
  obtain ⟨v, hv⟩ := exists_map_mul_radical_eq fam J (map F (fam.M J) (fam.P J) (fam.l J) m) u
  exact ⟨v, by rw [map_comp_apply_of_hom, hv]⟩

/-- An intersection of finitely many ideals of finite codimension has finite codimension. -/
theorem finite_quotient_iInf {A : Type*} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (I : Fin n → Ideal A) (hI : ∀ i, Module.Finite ℂ (A ⧸ (I i).restrictScalars ℂ)) :
    Module.Finite ℂ (A ⧸ (⨅ i, I i).restrictScalars ℂ) := by
  let L : A →ₗ[ℂ] (∀ i, A ⧸ (I i).restrictScalars ℂ) :=
    LinearMap.pi fun i => ((I i).restrictScalars ℂ).mkQ
  have hker : LinearMap.ker L = (⨅ i, I i).restrictScalars ℂ := by
    ext x
    simp [L, LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero, Submodule.mem_iInf]
  exact Module.Finite.of_injective (((⨅ i, I i).restrictScalars ℂ).liftQ L hker.ge)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le))

omit [IsClosedImmersion (fam.p J).hom.hom.left] in
variable (fam J) in
/-- **`𝔷`-finiteness from finitely many Levi slices.** Let `φ` be left invariant under
`U_J(𝔸)`, and suppose that `φ(m k) = Σ_i c_i(k) s_i(m)` for `m ∈ M_J(𝔸)` and `k ∈ K`, where
the `s_i` are smooth and `𝔷`-finite on `M_J(𝔸)`. Then `φ` is `𝔷`-finite: the inverse image,
under the Harish-Chandra restriction `𝔷(𝔤) → 𝔷(𝔪)` of `parabolicLeviCenterRestriction`, of
the intersection of the annihilators of the `s_i` has finite codimension and kills every
infinite slice of `φ`. -/
theorem isCenterFiniteFunction_of_leviSlices (hKJ : IsIwasawaCompact (fam.p J) K)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hcM : AdelicDifferentialCommutator F (fam.M J) (fam.leviSmooth J))
    {φ : AdelicGroupPoints F G → ℂ}
    (hleft : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p J) (fam.iU J)) φ)
    {n : ℕ} (s : Fin n → AdelicGroupPoints F (fam.M J) → ℂ) (c : K → Fin n → ℂ)
    (hφ : ∀ (m : AdelicGroupPoints F (fam.M J)) (k : K), φ (ι m * k.val) = ∑ i, c k i * s i m)
    (hs : ∀ i, IsAdelicSmoothFunction F (fam.M J) (s i))
    (hz : ∀ i, IsCenterFiniteFunction F (fam.M J) (fam.leviSmooth J) hcM (s i)) :
    IsCenterFiniteFunction F G hsmooth hcalc φ := by
  have hGred := fam.connectedReductive
  have hMred : IsConnectedReductive (fam.M J) := (fam.intrinsicStandardFamily J).connectedReductive
  have hmul : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  obtain ⟨pz, -, hpAction⟩ := parabolicLeviCenterRestriction F G (fam.P J) (fam.M J) (fam.U J)
    (fam.p J) (fam.iU J) (fam.l J) hGred (fam.isCompatible J).parabolic
    (fam.isUnipotentRadical J) (fam.isCompatible J).levi hmul hsmooth (fam.leviSmooth J) hcalc
    hcM 1
  choose I hI hIkill using hz
  let ZM := AdelicEnvelopingCenter F (fam.M J) (fam.leviSmooth J)
  have hIM := finite_quotient_iInf I hI
  refine ⟨(⨅ i, I i).comap pz.toRingHom, ?_, fun z hz b hb => ?_⟩
  · have : Module.Finite ℂ (ZM ⧸ ⨅ i, I i) :=
      (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ _)).mp hIM
    exact (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ _)).mpr
      (Langlands.Algebra.quotientFinite_comap pz _)
  have hzI : ∀ i, pz z ∈ I i := fun i => Ideal.mem_iInf.mp hz i
  let Fl : InfinitePlotSmoothFunctions F G := ⟨_, hb⟩
  let R := G.plotSmoothRightAction (CommAlgCat.of F (InfiniteAdeleRing F))
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  let RM := (fam.M J).plotSmoothRightAction (CommAlgCat.of F (InfiniteAdeleRing F))
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  have hVF : ∀ g v x, (R g Fl).val
      ((fam.U J).affinePointsTarget (fam.iU J ≫ fam.p J)
        (CommAlgCat.of F (InfiniteAdeleRing F)) v * x) = (R g Fl).val x := by
    intro g v x
    change functionInfiniteSlice F G φ b (_ * x * g) = functionInfiniteSlice F G φ b (x * g)
    rw [mul_assoc]
    exact functionInfiniteSlice_unipotent_mul (fam.iU J) hleft b v (x * g)
  apply Subtype.ext
  funext g
  change (plotSmoothCenterAction F G hsmooth hcalc z Fl).val g = 0
  have h1 : (plotSmoothCenterAction F G hsmooth hcalc z Fl).val g =
      (R g (plotSmoothCenterAction F G hsmooth hcalc z Fl)).val 1 := by
    rw [GroupScheme.plotSmoothRightAction_apply, one_mul]
  rw [h1, plotSmoothCenterAction_rightTranslation F G hsmooth hcalc hGred g z Fl]
  have h2 : ∀ w : InfinitePlotSmoothFunctions F G,
      w.val 1 = (infiniteLeviRestriction (q := fam.p J) (fam.l J) 1 w).val 1 := by
    intro w
    change w.val 1 = w.val ((fam.M J).affinePointsTarget (fam.l J ≫ fam.p J)
      (CommAlgCat.of F (InfiniteAdeleRing F)) 1 * 1)
    rw [map_one, one_mul]
  rw [h2, hpAction (R g Fl) (hVF g) z]
  obtain ⟨u, m₁, k, hg⟩ := exists_radical_levi_compact fam J hKJ (pair F G g b)
  let S : Fin n → InfinitePlotSmoothFunctions F (fam.M J) := fun i =>
    ⟨functionInfiniteSlice F (fam.M J) (s i) (finite F (fam.M J) m₁), (hs i).2.1 _⟩
  have h3 : infiniteLeviRestriction (q := fam.p J) (fam.l J) 1 (R g Fl) =
      ∑ i, c k i • RM (infinite F (fam.M J) m₁) (S i) := by
    apply Subtype.ext
    funext m
    obtain ⟨v, hv⟩ := exists_levi_mul_radical_eq (ofInfinite F (fam.M J) m) u
    have hpt : pair F G ((fam.M J).affinePointsTarget (fam.l J ≫ fam.p J)
        (CommAlgCat.of F (InfiniteAdeleRing F)) m * 1 * g) b =
        ιU v * (ι (ofInfinite F (fam.M J) m * m₁) * k.val) := by
      have h0 : pair F G ((fam.M J).affinePointsTarget (fam.l J ≫ fam.p J)
          (CommAlgCat.of F (InfiniteAdeleRing F)) m * 1 * g) b =
          ofInfinite F G ((fam.M J).affinePointsTarget (fam.l J ≫ fam.p J)
            (CommAlgCat.of F (InfiniteAdeleRing F)) m) * pair F G g b := by
        rw [ofInfinite_eq_pair, pair_mul, mul_one, one_mul]
      rw [h0, hg, ← map_ofInfinite, ← mul_assoc, hv, mul_assoc, ← mul_assoc (ι _), ← map_mul]
    have hm : ofInfinite F (fam.M J) m * m₁ =
        pair F (fam.M J) (m * infinite F (fam.M J) m₁) (finite F (fam.M J) m₁) := by
      rw [ofInfinite_eq_pair, pair_mul_right, one_mul]
    change φ (pair F G _ b) = _
    rw [hpt, hleft (ιU v) ⟨v, rfl⟩, hφ, hm]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rfl
  rw [h3, map_sum]
  refine (congrArg (fun w : InfinitePlotSmoothFunctions F (fam.M J) => w.val 1)
    (Finset.sum_eq_zero fun i _ => ?_)).trans rfl
  rw [map_smul, ← plotSmoothCenterAction_rightTranslation F (fam.M J) (fam.leviSmooth J) hcM hMred,
    hIkill i (pz z) (hzI i) _ _, map_zero, smul_zero]

variable (fam J) in
/-- **Height of the Levi component.** Every `g ∈ G(𝔸)` is `u m k` with `u ∈ U_J(𝔸)`,
`m ∈ M_J(𝔸)` and `k ∈ K`, where the height of `m` (for the restriction of `rho` to `M_J`) is
bounded by a constant times a fixed power of the height of `g`. -/
theorem exists_levi_height_le (hKJ : IsIwasawaCompact (fam.p J) K) {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ j : ℕ, ∀ g : AdelicGroupPoints F G,
      ∃ (u : AdelicGroupPoints F (fam.U J)) (m : AdelicGroupPoints F (fam.M J)) (k : K),
        g = ιU u * (ι m * k.val) ∧
        adelicHeight F (fam.M J) (rho.restrict (fam.l J ≫ fam.p J)) m ≤
          E * adelicHeight F G rho g ^ j := by
  let rhoM := rho.restrict (fam.l J ≫ fam.p J)
  let rhoP := fam.p J ≫ rho
  let H := adelicHeight F G rho
  let : IsClosedImmersion rho.hom.hom.left := hrho
  have hP : IsClosedSubgroup rhoP := by
    change IsClosedImmersion (fam.p J ≫ rho).hom.hom.left
    simp only [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have := fam.isIso_subgroupMultiplication_levi_radical J
  let π := leviRetraction (fam.l J) (fam.iU J) (fam.isUnipotentRadical J).1.isNormal
  obtain ⟨E, hE, j, hLevi⟩ := closedImmersionAdelicHeightDomination F (fam.P J) N N
    rhoP (π ≫ rhoM) hN hN hP
  obtain ⟨L₀, hL₀⟩ := (hKJ.isCompact.image (continuous_adelicHeight F G rho hN)).bddAbove
  refine ⟨E * max L₀ 1 ^ j, mul_nonneg (zero_le_one.trans hE)
    (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _), j, fun g => ?_⟩
  obtain ⟨q, k, hk, hg⟩ := hKJ.exists_eq g
  obtain ⟨u, hu⟩ := exists_map_eq_radical_mul_leviProjection fam J q
  refine ⟨u, fam.leviProjection J q, ⟨k, hk⟩, by rw [← hg, hu, mul_assoc], ?_⟩
  have hhg : 0 ≤ H g := zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  have hpk : map F (fam.P J) G (fam.p J) q = g * k⁻¹ := by rw [← hg, mul_inv_cancel_right]
  have hHQ : adelicHeight F (fam.P J) rhoP q ≤ H g * max L₀ 1 := by
    rw [← adelicHeight_map_eq_adelicHeight_comp (fam.p J) rho q, hpk]
    exact (adelicHeight_mul_le F G rho hN _ _).trans (mul_le_mul_of_nonneg_left
      ((hL₀ ⟨k⁻¹, K.inv_mem hk, rfl⟩).trans (le_max_left _ _)) hhg)
  calc
    adelicHeight F (fam.M J) rhoM (fam.leviProjection J q) =
        adelicHeight F (fam.P J) (π ≫ rhoM) q := adelicHeight_map_eq_adelicHeight_comp π rhoM q
    _ ≤ E * adelicHeight F (fam.P J) rhoP q ^ j := hLevi q
    _ ≤ E * (H g * max L₀ 1) ^ j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_adelicHeight F (fam.P J) rhoP hN q)) hHQ j)
      (zero_le_one.trans hE)
    _ = E * max L₀ 1 ^ j * H g ^ j := by rw [mul_pow]; ring

/-- **Moderate growth from finitely many Levi slices.** Let `φ` be left invariant under
`U_J(𝔸)`, and suppose that `φ(m k) = Σ_i c_i(k) s_i(m)` for `m ∈ M_J(𝔸)` and `k ∈ K`, with the
`c_i` continuous on `K` and the `s_i` of moderate growth on `M_J(𝔸)` for the restriction of
`rho`. Then `φ` has moderate growth on `G(𝔸)` for `rho`. -/
theorem hasModerateGrowthFunction_of_leviSlices (hKJ : IsIwasawaCompact (fam.p J) K) {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {φ : AdelicGroupPoints F G → ℂ}
    (hleft : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p J) (fam.iU J)) φ)
    {n : ℕ} (s : Fin n → AdelicGroupPoints F (fam.M J) → ℂ) (c : K → Fin n → ℂ)
    (hc : ∀ i, Continuous fun k => c k i)
    (hφ : ∀ (m : AdelicGroupPoints F (fam.M J)) (k : K), φ (ι m * k.val) = ∑ i, c k i * s i m)
    (hs : ∀ i, HasModerateGrowthFunction F (fam.M J) (rho.restrict (fam.l J ≫ fam.p J)) (s i)) :
    HasModerateGrowthFunction F G rho φ := by
  rw [hasModerateGrowthFunction_iff_hasHeightGrowth hN]
  simp only [hasModerateGrowthFunction_iff_hasHeightGrowth hN] at hs
  choose C r hC hr hbound using hs
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKJ.isCompact
  have hB : ∀ i, ∃ B : ℝ, ∀ k : K, ‖c k i‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_range (hc i).norm).bddAbove
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  choose B hB using hB
  obtain ⟨E, hE, j, hH⟩ := exists_levi_height_le fam J hKJ rho hN hrho
  let R : ℝ := ∑ i, r i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hr i
  let D : ℝ := ∑ i, max (B i) 0 * C i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hC i)
  refine ⟨D * E ^ R, j * R, mul_nonneg hD (Real.rpow_nonneg hE _),
    mul_nonneg (Nat.cast_nonneg _) hR, fun g => ?_⟩
  obtain ⟨u, m, k, hg, hm⟩ := hH g
  have hM1 : 1 ≤ adelicHeight F (fam.M J) (rho.restrict (fam.l J ≫ fam.p J)) m :=
    one_le_adelicHeight F (fam.M J) _ hN m
  have hH0 : 0 ≤ adelicHeight F G rho g := zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  have hφg : φ g = ∑ i, c k i * s i m := by rw [hg, hleft (ιU u) ⟨u, rfl⟩, hφ]
  rw [hφg]
  calc
    ‖∑ i, c k i * s i m‖ ≤ ∑ i, ‖c k i * s i m‖ := norm_sum_le _ _
    _ ≤ ∑ i, max (B i) 0 * C i *
        adelicHeight F (fam.M J) (rho.restrict (fam.l J ≫ fam.p J)) m ^ R :=
      Finset.sum_le_sum fun i _ => by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul ((hB i k).trans (le_max_left _ _)) ((hbound i m).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1
            (Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ i))) (hC i)))
          (norm_nonneg _) (le_max_right _ _)
    _ = D * adelicHeight F (fam.M J) (rho.restrict (fam.l J ≫ fam.p J)) m ^ R := by
      rw [Finset.sum_mul]
    _ ≤ D * (E * adelicHeight F G rho g ^ j) ^ R :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hM1) hm hR) hD
    _ = D * E ^ R * adelicHeight F G rho g ^ ((j : ℝ) * R) := by
      rw [Real.mul_rpow hE (pow_nonneg hH0 _), ← Real.rpow_natCast, ← Real.rpow_mul hH0,
        mul_assoc]

end ParabolicSliceAutomorphy

open ParabolicSliceAutomorphy in
/-- **The slice criterion for automorphy, from smoothness along an Iwasawa subgroup**
(Mœglin–Waldspurger I.2.17, "if" direction). Put `φ = f · m_{P_J}^{-ρ_{P_J}}`. Then
`φ(m k) = δ_{P_J}(m)^{-1/2} f(m k)` is the normalized slice of `f` at `k`, so `φ` is smooth
along `P_J(𝔸_∞)` after every right translation by `K` and is smooth by the premise; finitely many
normalized slices span all of them (`normalizedLeviSliceBasis`), so `φ` is `𝔷`-finite and of
moderate growth; and `f = φ · m_{P_J}^{ρ_{P_J}}` is automorphic by `parameterTwistAutomorphy`. -/
theorem parabolicSliceAutomorphyCriterionReduction :
    ParabolicSliceAutomorphyCriterionReductionStatement := by
  intro hS F _ _ G _ _ _ fam J K hKmin hKmax hKlevi N d rho hsmooth hrho f hleft hcont hlevel
    hKfin hslice
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  have hKbot : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K := by
    have h : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
      Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
    rw [← h]
    exact hKmin
  have hKJ : IsIwasawaCompact (fam.p J) K := fam.isIwasawaCompact_of_bot hKbot J
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have := subsingleton_adelicGroupPoints_of_closed_zeroMatrix rho hrho
    refine isAutomorphicFunctionOn_of_subsingleton hsmooth _ _ _ rho hleft
      ⟨‖f 1‖ + 1, by positivity, 0, fun g => ?_⟩
    rw [Subsingleton.elim g 1, Real.rpow_zero, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  let half := halfModulusParameter F (fam.P J)
  let φ := hKJ.parameterTwist f (-half)
  have hφleft : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) φ :=
    hKJ.isLeftInvariantUnder_parameterTwist (fam.iU J) (fam.l J)
      (fam.isUnipotentRadical J).1.isUnipotent hleft _
  have hφU : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p J) (fam.iU J)) φ :=
    fun x hx g => hφleft x (Subgroup.mem_sup_left hx) g
  have hφcont : Continuous φ := hKJ.continuous_parameterTwist hcont _
  have hφlevel : ∃ L : Subgroup (FiniteAdelicGroupPoints F G),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∀ l ∈ L, ∀ g : AdelicGroupPoints F G, φ (g * ofFinite F G l) = φ g := by
    obtain ⟨L, hLo, hL⟩ := hlevel
    refine ⟨L ⊓ K.map (finite F G).toMonoidHom,
      hLo.inter (IsMaximalCompactSubgroup.isOpen_finite F G K hKmax), fun b hb g => ?_⟩
    have hbK : ofFinite F G b ∈ K :=
      IsMaximalCompactSubgroup.map_finite_le_comap_ofFinite hKmax hb.2
    simp only [φ, IsIwasawaCompact.parameterTwist, hL b hb.1 g,
      hKJ.heightPower_mul_right _ g hbK]
  have hφfin := hKJ.isInfiniteSubgroupFiniteFunction_parameterTwist hKfin (-half)
  have hφslice : ∀ (m : AdelicGroupPoints F (fam.M J)) (k : K),
      φ (map F (fam.M J) G (fam.l J ≫ fam.p J) m * k.val) =
        normalizedLeviValue (fam.p J) (fam.l J) f m k.val :=
    fun m k => parameterTwist_levi_mul hKJ f m k.2
  have hφP : ∀ (q : AdelicGroupPoints F (fam.P J)) {k : AdelicGroupPoints F G}, k ∈ K →
      φ (map F (fam.P J) G (fam.p J) q * k) =
        normalizedLeviValue (fam.p J) (fam.l J) f (fam.leviProjection J q) k := by
    intro q k hk
    obtain ⟨u, hu⟩ := exists_map_eq_radical_mul_leviProjection fam J q
    rw [hu, mul_assoc, hφU (map F (fam.U J) G (fam.iU J ≫ fam.p J) u) ⟨u, rfl⟩]
    exact parameterTwist_levi_mul hKJ f _ hk
  have hφsm : IsAdelicSmoothFunction F G φ := by
    refine hS F G (fam.P J) (fam.p J) K hKJ hKmax hsmooth φ hφcont hφlevel hφfin
      fun k hk b => ?_
    have := fam.isIso_subgroupMultiplication_levi_radical J
    let π := leviRetraction (fam.l J) (fam.iU J) (fam.isUnipotentRadical J).1.isNormal
    let b' := (fam.P J).affinePointsTarget π
      (CommAlgCat.of F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) b
    have h := comp_affinePointsTarget_mem_infinitePlotSmoothFunctions π 1 1
      ((hslice ⟨k, hk⟩).2.1.2.1 b')
    have heq : functionInfiniteSlice F (fam.P J)
        (fun q => φ (map F (fam.P J) G (fam.p J) q * k)) b =
        fun a => functionInfiniteSlice F (fam.M J)
          (fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k) b'
          (1 * (fam.P J).affinePointsTarget π (CommAlgCat.of F (InfiniteAdeleRing F)) a * 1) := by
      funext a
      rw [one_mul, mul_one]
      unfold functionInfiniteSlice
      beta_reduce
      rw [hφP _ hk]
      exact congrArg (fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k)
        (Automorphic.GroupSchemeFunctions.map_pair π a b)
    rw [heq]
    exact h
  have hfφ : f = hKJ.parameterTwist φ half := by
    funext g
    simp only [φ, IsIwasawaCompact.parameterTwist]
    rw [mul_assoc, hKJ.heightPower_neg_mul_self, mul_one]
  have hfsm : IsAdelicSmoothFunction F G f := by
    rw [hfφ]
    exact hKJ.isAdelicSmoothFunction_parameterTwist hKmax hsmooth hφsm half
  obtain ⟨n, k₀, c, hc, hbasis⟩ :=
    normalizedLeviSliceBasis (K := K) (fam.p J) (fam.l J) hKmax f hfsm hKfin
  let s : Fin n → AdelicGroupPoints F (fam.M J) → ℂ := fun i m =>
    normalizedLeviValue (fam.p J) (fam.l J) f m (k₀ i).val
  have hφs : ∀ (m : AdelicGroupPoints F (fam.M J)) (k : K),
      φ (map F (fam.M J) G (fam.l J ≫ fam.p J) m * k.val) = ∑ i, c k i * s i m :=
    fun m k => by rw [hφslice, hbasis]
  have hφaut : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J φ :=
    ⟨hφleft, hφsm, hφfin,
      isCenterFiniteFunction_of_leviSlices fam J hKJ hsmooth _ _ hφU s c hφs
        (fun i => (hslice (k₀ i)).2.1) (fun i => (hslice (k₀ i)).2.2.2.1),
      hasModerateGrowthFunction_of_leviSlices hKJ rho hN hrho hφU s c hc hφs
        (fun i => (hslice (k₀ i)).2.2.2.2)⟩
  rw [hfφ]
  exact parameterTwistAutomorphy F G fam J K hKJ hKmax hKbot hKlevi rho hsmooth hrho φ hφaut half

end Langlands.Global
