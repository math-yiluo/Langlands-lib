import Langlands.Global.AdelicParabolicSliceAutomorphyReduction
import Langlands.Global.AdelicParameterCharacterDifferential
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Automorphic.GroupSchemePlotSmoothRightCovariance

/-! # The centre action on a finite sum of Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions Algebra.EnvelopingCharacterShift

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K L : Subgroup (AdelicGroupPoints F G)}

attribute [local instance] isClosedImmersion_p

local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "GA" => AdelicGroupPoints F G
local notation "MA" => AdelicGroupPoints F M
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "Mf" => FiniteAdelicGroupPoints F M
local notation "PM" => ComplexCharacterParameter F P
local notation "lev" => map F M G (fam.l J ≫ fam.p J)
local notation "rad" => map F (fam.U J) G (fam.iU J ≫ fam.p J)
local notation "levP" => map F M P (fam.l J)
local notation "ρ" => halfModulusParameter F P
local notation "hs" => fam.leviSmooth J
local notation "hc" => adelicDifferentialCommutator_of_smooth F M hs
local notation "Act" => plotSmoothCenterAction F M hs hc
local notation "χ" => leviParameterCharacter F (fam.l J)
local notation "δ" => fun eta : PM => plotSmoothCharacterDifferential F M hs (χ eta)
local notation "V" => InfinitePlotSmoothFunctions F M
local notation "Z" => AdelicEnvelopingCenter F M hs
local notation "IM" => 𝓘(ℝ, smoothModel F (fam.leviDim J))

private theorem leviParameterCharacter_shift (eta : PM) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hs
    letI := smoothLieGroup F M hs
    letI : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
    ∃ (hχ : χ eta ∈ V)
      (hδ : ∀ X Y : AdelicComplexLieAlgebra F M hs, δ eta ⁅X, Y⁆ = 0),
      ∀ (z : Z) (f : V),
        Act z (plotSmoothMultiplication F M (χ eta) hχ f) =
          plotSmoothMultiplication F M (χ eta) hχ (Act (centerShift (δ eta) hδ z) f) := by
  let hχ : χ eta ∈ V := parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions (fam.l J) eta
  have hOne : χ eta 1 = 1 := by
    change parameterPower F P eta (levP (ofInfinite F M 1)) = 1
    simp only [map_one, parameterPower, map_zero, Complex.exp_zero,
      characterLog_one]
  obtain ⟨hb, ha⟩ := plotSmoothCharacterShift F M hs hc (χ eta) hχ
    (parameterPower_map_ofInfinite_mul (fam.l J) eta) hOne
  exact ⟨hχ, hb, ha⟩

/-- The shift attached to the Levi parameter is defined on the centre. -/
theorem leviParameterCharacter_differential_lie_eq_zero (eta : PM) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hs
    letI := smoothLieGroup F M hs
    letI : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
    ∀ X Y : AdelicComplexLieAlgebra F M hs, δ eta ⁅X, Y⁆ = 0 := by
  intro X Y
  obtain ⟨_, hb, _⟩ := leviParameterCharacter_shift fam J eta
  exact hb X Y

variable (hK : IsIwasawaCompact (fam.p J) K) (hL : IsIwasawaCompact (fam.p J) L)

/-- A scalar centre relation on all intrinsic slices gives the same scalar relation on the
twisted ambient function after shifting the operator by the outer character differential. -/
def RelativeLeviSliceCenterActionStatement : Prop :=
  have := hL
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F M hs
  letI := smoothLieGroup F M hs
  letI : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
  ∀ {I : Type} [Fintype I] (b : InfiniteAdelicGroupPoints F G)
    (φ : GA → ℂ) (S : I → MA → ℂ) (c : L → I → ℂ),
    (∀ i, IsAdelicSmoothFunction F M (S i)) →
    (∀ (u : AdelicGroupPoints F (fam.U J)) (m : MA) (k : L),
      φ ((rad u * (lev m * k.val)) * ofInfinite F G b) =
        parameterPower F P ρ (levP m) * ∑ i, c k i * S i m) →
    ∀ (eta : PM) (z : Z) (a : ℂ),
      (∀ i (f : Mf) (h : functionInfiniteSlice F M (S i) f ∈ V),
        Act (centerShift (δ (ρ + eta))
          (fam.leviParameterCharacter_differential_lie_eq_zero J (ρ + eta)) z) ⟨_, h⟩ =
          a • (⟨_, h⟩ : V)) →
      ∀ g : GA,
        ∃ h : (fun x : M∞ => hK.parameterTwist φ eta (lev (ofInfinite F M x) * g)) ∈ V,
          (plotSmoothEnvelopingAction F M hs hc z.val ⟨_, h⟩).val 1 =
            a * hK.parameterTwist φ eta g

set_option maxHeartbeats 2300000 in
theorem relativeLeviSliceCenterAction : fam.RelativeLeviSliceCenterActionStatement J hK hL := by
  classical
  intro I _ b φ S c hS hφ eta z a hAct g
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hs
  let := smoothLieGroup F M hs
  let : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
  let b₀ := ofInfinite F G b
  obtain ⟨u, m, k, hg⟩ := ParabolicSliceAutomorphy.exists_radical_levi_compact fam J hL (g * b₀⁻¹)
  have hg' : g = (rad u * (lev m * k.val)) * b₀ := by
    rw [← hg, inv_mul_cancel_right]
  have horbit (x : M∞) :
      φ (lev (ofInfinite F M x) * g) =
        parameterPower F P ρ (levP (ofInfinite F M x * m)) *
          ∑ i, c k i * S i (ofInfinite F M x * m) := by
    obtain ⟨v, hv⟩ :=
      ParabolicSliceAutomorphy.exists_levi_mul_radical_eq (fam := fam) (J := J) (ofInfinite F M x) u
    have heq : lev (ofInfinite F M x) * g =
        (rad v * (lev (ofInfinite F M x * m) * k.val)) * b₀ := by
      calc
        _ = ((lev (ofInfinite F M x) * rad u) * (lev m * k.val)) * b₀ := by
          rw [hg']
          group
        _ = _ := by
          rw [hv, map_mul]
          group
    rw [heq, hφ]
  let B : ℂ := parameterPower F P ρ (levP m) * hK.heightPower eta g
  let S₀ (i : I) : V := ⟨functionInfiniteSlice F M (S i) (finite F M m), (hS i).2.1 _⟩
  let R := (fam.M J).plotSmoothRightAction (CommAlgCat.of F (InfiniteAdeleRing F))
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  let H : V := ∑ i, (c k i) • R (infinite F M m) (S₀ i)
  obtain ⟨hχ, hδ, hTwist⟩ := leviParameterCharacter_shift fam J (ρ + eta)
  let W : V := B • plotSmoothMultiplication F M (χ (ρ + eta)) hχ H
  have hW (x : M∞) : W.val x = hK.parameterTwist φ eta (lev (ofInfinite F M x) * g) := by
    have hR (i : I) : (R (infinite F M m) (S₀ i)).val x = S i (ofInfinite F M x * m) := by
      rw [GroupScheme.plotSmoothRightAction_apply]
      change S i (pair F M (x * infinite F M m) (finite F M m)) = _
      rw [ofInfinite_eq_pair, pair_mul_right, one_mul]
    have hHeight : hK.heightPower eta (lev (ofInfinite F M x) * g) =
        χ eta x * hK.heightPower eta g := by
      rw [map_comp_apply_of_hom, hK.heightPower_map_mul]
      rfl
    simp only [W, H, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
      Finset.sum_apply, plotSmoothMultiplication_apply, hR, IsIwasawaCompact.parameterTwist,
      horbit, hHeight, map_mul, InducedInnerProductIntegrable.parameterPower_mul,
      leviParameterCharacter, InducedInnerProductIntegrable.parameterPower_add, B]
    ring
  have hEq : W.val = fun x => hK.parameterTwist φ eta (lev (ofInfinite F M x) * g) := funext hW
  have hSmooth : (fun x => hK.parameterTwist φ eta (lev (ofInfinite F M x) * g)) ∈ V :=
    hEq ▸ W.property
  refine ⟨hSmooth, ?_⟩
  change (Act z ⟨_, hSmooth⟩).val 1 = _
  rw [← show W = ⟨_, hSmooth⟩ from Subtype.ext hEq]
  let z' := centerShift (δ (ρ + eta)) hδ z
  have hH : Act z' H = a • H := by
    have hOne (i : I) : Act z' (R (infinite F M m) (S₀ i)) =
        a • R (infinite F M m) (S₀ i) := by
      rw [← plotSmoothCenterAction_rightTranslation F M hs hc
        (fam.isCompatible J).levi.isConnectedReductive (infinite F M m) z' (S₀ i),
        show Act z' (S₀ i) = a • S₀ i from hAct i _ _, map_smul]
    simp only [H, map_sum, map_smul, hOne]
    rw [Finset.smul_sum]
    simp only [smul_smul, mul_comm a]
  have hActW : Act z W = a • W := by
    simp only [W, map_smul, hTwist, show Act (centerShift (δ (ρ + eta)) hδ z) H = a • H from hH,
      smul_smul, mul_comm a]
  rw [hActW, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hW]
  simp only [map_one, one_mul]

end Langlands.Global.StandardParabolicFamily
