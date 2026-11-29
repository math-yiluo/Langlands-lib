import Langlands.Global.AdelicCharacteristicShellErrorIntegral
import Langlands.Global.AdelicSiegelSplitRays
import Langlands.Global.AdelicSiegelHalfModulus
import Langlands.Global.AdelicSiegelPointTorusFactor

/-! # Actual Siegel representatives and moduli of characteristic shell points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TensorProduct
open scoped CategoryTheory.MonObj TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation
  PositiveRealTorus ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "A" => AdelicGroupPoints F G
local notation "Id" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "pf" => fam.p fam.bot
local notation "Ps" => Standard.parabolicScheme fam.i fam.ν ∅
local notation "ps" => Standard.parabolicHom fam.i fam.ν ∅
local notation "hs" => fam.isIwasawaCompact_standardBot hK
local notation "H₀" => fam.minimalHeight hK
local notation "Sh" => characteristicShell fam.connectedReductive fam.maximalSplit fam.coroots

local instance : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
local instance : IsClosedImmersion (pf).hom.hom.left := fam.isClosedImmersion_p fam.bot

set_option maxHeartbeats 1900000 in
private theorem minimalShellHalfModulus_eq_of_minimalHeight {x y : A} (h : H₀ x = H₀ y) :
    fam.minimalShellHalfModulus hK x = fam.minimalShellHalfModulus hK y := by
  let p := fam.p fam.bot
  have hRange : SubgroupFunctor.range ps = SubgroupFunctor.range p :=
    (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2.trans (fam.isCompatible fam.bot).parabolic_eq.symm
  let f := SubgroupFunctor.rangeFactor ps p hRange.le
  have hf : f ≫ p = ps := SubgroupFunctor.rangeFactor_comp _ _ _
  have hComp (g : A) : hK.height g = realCharacterDualMap F Ps (fam.P fam.bot) f ((hs).height g) := by
    obtain ⟨q, k, hk, hg⟩ := (hs).exists_eq g
    rw [← hg, (hs).height_eq hk rfl, ← characterLog_map]
    exact hK.height_eq hk (by rw [← map_comp_apply_of_hom, hf])
  have hHeight : (hs).height x = (hs).height y := by
    apply AddMonoidHom.ext
    intro χ
    have hp := congrArg (RealTorusSpace.pair fam.T (restrictToTorus F fam.i fam.ν ∅ ((1 : ℝ) ⊗ₜ[ℤ] χ))) h
    change RealTorusSpace.pair fam.T _ (toA0 fam.maximalSplit.isSplitSubtorus.1 fam.bijective_restrictToTorus_bot ((hs).height x)) =
      RealTorusSpace.pair fam.T _ (toA0 fam.maximalSplit.isSplitSubtorus.1 fam.bijective_restrictToTorus_bot ((hs).height y)) at hp
    rw [pair_toA0, pair_toA0, realParameterPairing_tmul, realParameterPairing_tmul, one_mul, one_mul] at hp
    exact hp
  unfold minimalShellHalfModulus IsIwasawaCompact.heightPower
  rw [hComp x, hComp y, hHeight]

variable (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))
  {Ts : CommGroupScheme (Spec (CommRingCat.of F))} (j : Ts ⟶ fam.T)

local notation "Torus" => intrinsicSubgroup F Ts
local notation "aG" => positiveMap F G fam.T fam.i Ts j
local notation "modulus" => siegelModulus F G fam.T fam.i fam.ν Ts j

/-- Shell points admit a minimal-parabolic rational translate in a single weak Siegel set,
with the same shell height and the same actual minimal half modulus. -/
def CharacteristicShellSiegelRepresentativeStatement : Prop :=
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν Ts j → C.compactSubgroup = K → IsRationalCovering C →
  ∀ T₀ : V fam.T, ∃ τ : ℝ≥0ˣ,
    ∀ (Q : Id) (Tp S : V fam.T) (x : normOneSubgroup F G),
      x ∈ fam.characteristicShellPoints Q hK C T₀ Tp S →
      ∃ (delta : A), delta ∈ parabolicRationalImage ps ∧
      ∃ (a : Torus) (X : V fam.T),
        X ∈ Sh Q T₀ Tp S ∧
        IsSiegelPoint F G fam.T fam.i fam.ν Ts j C τ {1} a (delta * x.val) ∧
        delta * x.val ∈ normOneSubgroup F G ∧
        fam.minimalShellHalfModulus hK x.val = (Real.sqrt (modulus a) : ℂ) ∧
        ∀ α ∈ Δ, eval fam.T α X = characterLog F Ts.toGrp a.val (j ≫ α)

set_option maxHeartbeats 6200000 in
theorem characteristicShellSiegelRepresentative :
    fam.CharacteristicShellSiegelRepresentativeStatement hK C j := by
  classical
  intro hsetup hC hcov T₀
  let : Fintype Δ := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).fintype
  let b := -∑ α : Δ, |eval fam.T α.val T₀|
  let τ : ℝ≥0ˣ := Units.mk0 (Real.toNNReal (Real.exp b)) (ne_of_gt (Real.toNNReal_pos.mpr (Real.exp_pos _)))
  have hτ : Real.log ((τ : ℝ≥0) : ℝ) = b := by
    change Real.log (Real.toNNReal (Real.exp b) : ℝ) = b
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.log_exp]
  obtain ⟨T₁, hT₁⟩ := exists_strict_lower_cutoff (i := fam.i) (ν := fam.ν) T₀
  refine ⟨τ, fun Q Tp S x hx => ?_⟩
  have hcut (X : V fam.T) (hX : X ∈ Sh Q T₀ Tp S) (α : characterLattice fam.T) (hα : α ∈ Δ) :
      0 < eval fam.T α (X - T₁) := hT₁ X α hα (hX.2.2.1 α hα)
  obtain ⟨delta, hdelta, hy, hX⟩ := exists_siegelRepresentative_of_mem_characteristicHeightProduct fam.connectedReductive
    fam.maximalSplit fam.generic (hs) fam.bijective_restrictToTorus_bot C hC hcov hcut hx
  let y := delta * x.val
  let X := H₀ y
  have hdeltaRat : delta ∈ rationalImage F ps := (mem_parabolicRationalImage_iff _ _).mp hdelta
  have hyOne : y ∈ normOneSubgroup F G := (normOneSubgroup F G).mul_mem
    (rationalSubgroup_le_normOneSubgroup F G (rationalImage_le_rationalSubgroup ps hdeltaRat)) x.property
  obtain ⟨n, hn, m, hm, t, _, k, hk, hProd⟩ :=
    (mem_siegelSet_iff fam.maximalSplit (hs) fam.bijective_restrictToTorus_bot C _ _ _).mp hy
  let u := map F (Standard.unipotentScheme fam.i fam.ν ∅) G (Standard.unipotentHom fam.i fam.ν ∅) n
  let v := map F (Standard.leviScheme fam.i fam.ν ∅) G (Standard.leviHom fam.i fam.ν ∅) m.val
  let w := positiveTorusMap F fam.i t
  have hProd' : y = u * v * w * k := hProd.symm
  have hu : u ∈ normOneSubgroup F G := by
    apply (characterLog_eq_zero_iff F G _).mp
    change characterLog F G (map F _ G (Standard.unipotentHom fam.i fam.ν ∅) n) = 0
    rw [characterLog_map, characterLog_eq_zero_of_isUnipotent
      (hsetup.isUnipotent_standard F G fam.T fam.i fam.ν Ts j), map_zero]
  have hv : v ∈ normOneSubgroup F G := by
    apply (characterLog_eq_zero_iff F G _).mp
    change characterLog F G (map F _ G (Standard.leviHom fam.i fam.ν ∅) m.val) = 0
    rw [characterLog_map, (characterLog_eq_zero_iff F _ _).mpr m.property, map_zero]
  have hkOne := compactSubgroup_le_normOneSubgroup F G K hK.isCompact (hC ▸ hk)
  have hw : w ∈ normOneSubgroup F G := by
    have he : w = (u * v)⁻¹ * y * k⁻¹ := by rw [hProd']; group
    rw [he]
    exact (normOneSubgroup F G).mul_mem ((normOneSubgroup F G).mul_mem
      ((normOneSubgroup F G).inv_mem ((normOneSubgroup F G).mul_mem hu hv)) hyOne)
      ((normOneSubgroup F G).inv_mem hkOne)
  obtain ⟨a, ha⟩ := fam.exists_siegelTorus_lift_of_characterLog_eq_zero j hsetup t
    ((characterLog_eq_zero_iff F G _).mpr hw)
  have hwA : aG a = w := by
    change map F Ts.toGrp G (CommGroupScheme.groupHom j ≫ fam.i) a.val = w
    rw [map_comp_apply_of_hom, ha]
    rfl
  have hHeight : X = H₀ w := by
    change H₀ y = H₀ w
    rw [hProd']
    exact height_siegel_product fam.connectedReductive fam.maximalSplit
      fam.generic (hs) fam.bijective_restrictToTorus_bot n m t (hC ▸ hk)
  have hLog (α : characterLattice fam.T) :
      eval fam.T α X = characterLog F Ts.toGrp a.val (j ≫ α) := by
    rw [hHeight]
    change eval fam.T α (height fam.maximalSplit (hs) fam.bijective_restrictToTorus_bot
      (positiveTorusMap F fam.i t)) = _
    rw [eval_height_positiveTorusMap]
    change characterLog F fam.T.toGrp t.val α = _
    rw [← ha, characterLog_map]
    rfl
  have hCh : a ∈ weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν τ := by
    apply (mem_weakSimpleRootChamber_iff_log F Ts fam.T j G fam.i fam.ν τ a).mpr
    intro α hα
    have hb : b ≤ eval fam.T α T₀ := by
      have hSum : |eval fam.T α T₀| ≤ ∑ β : Δ, |eval fam.T β.val T₀| :=
        Finset.single_le_sum (fun β _ => abs_nonneg (eval fam.T β.val T₀)) (Finset.mem_univ (⟨α, hα⟩ : Δ))
      linarith [neg_le_abs (eval fam.T α T₀)]
    have hLow := hX.2.2.1 α hα
    rw [map_sub] at hLow
    rw [hτ, ← hLog]
    exact hb.trans (sub_nonneg.mp hLow)
  refine ⟨delta, hdelta, a, X, hX, ?_, hyOne, ?_, fun α _ => hLog α⟩
  · refine ⟨1, Subgroup.one_mem _, n, hn, m, hm, hCh, k, hk, 1, mem_singleton _, ?_⟩
    change y = 1 * (u * v * aG a * k) * 1
    rw [hwA, one_mul, mul_one]
    exact hProd'
  · have hR : H₀ x.val = X := by
      obtain ⟨q, hq⟩ := hdeltaRat
      change map F Ps G ps (rational F Ps q) = delta at hq
      change H₀ x.val = H₀ (delta * x.val)
      rw [← hq]
      unfold minimalHeight height
      rw [(hs).height_rational_mul]
    have he : H₀ x.val = H₀ (aG a) := (hR.trans hHeight).trans (congrArg (H₀) hwA.symm)
    let z := map F Ts.toGrp (fam.P fam.bot) (CommGroupScheme.groupHom j ≫ fam.torus fam.bot ≫ fam.l fam.bot) a.val
    have hz : map F (fam.P fam.bot) G (fam.p fam.bot) z = aG a := by
      dsimp only [z]
      rw [← map_comp_apply_of_hom, Category.assoc, Category.assoc, fam.torus_comp]
      rfl
    rw [fam.minimalShellHalfModulus_eq_of_minimalHeight hK he, ← hz]
    unfold minimalShellHalfModulus IsIwasawaCompact.heightPower
    rw [hK.height_map]
    exact fam.halfModulus_bot_eq_siegelSqrt hsetup a

end Langlands.Global.StandardParabolicFamily
