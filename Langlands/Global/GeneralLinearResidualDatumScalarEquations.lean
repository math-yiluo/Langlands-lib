import Langlands.Global.GeneralLinearResidualDatumTranslation
import Langlands.Global.GeneralLinearResidualDatumDifferenceEquations

/-! # Scalar difference equations from a detected cuspidal datum -/

noncomputable section
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)


variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
variable {φ : AdelicGL F (a + 1) → ℂ} {h : (Fin b → ℝ) → ℂ}

open Filter CuspidalPairFunctionalEquation
open CompletionPadic (padicField)
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke

/-- The elementary symmetric polynomials in the weighted translations act with the
coefficients of the specified spectrum. -/
def IsHeightHeckeSolution {n : ℕ} {B E : Type} [Fintype B] [AddCommMonoid E]
    (u : B → ℂˣ) (A : Eigenvalues n) (Y : B → E) (f : E → ℂ) : Prop :=
  ∀ (i : Fin (n + 1)) (x : E),
    (∑ s ∈ Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val),
      (∏ j ∈ s, (u j : ℂ)) * f (x + ∑ j ∈ s, Y j)) = elementaryCoefficient A i.val * f x

omit [CompactSpace (AdeleQuotient F)] in
private theorem packet_combination {J : Type} (I : Finset J) (c : J → ℂ) (z : ℂ)
    (g : J → (Fin b → ℝ) → ℂ) (hg : ∀ i, HasCompactSupport (g i)) (hs : HasCompactSupport h)
    (q : Q₁) : datumPacketOnQuotient F a d hd φ
      (fun u => (∑ i ∈ I, c i * g i u) - z * h u) q =
      (∑ i ∈ I, c i * datumPacketOnQuotient F a d hd φ (g i) q) -
      z * datumPacketOnQuotient F a d hd φ h q := by
  have h₁ := hasSum_sum (s := I) fun i _ =>
    (summable_datumPacketOnQuotient F a d hd φ (hg i) q).hasSum.mul_left (c i)
  have h₂ := (summable_datumPacketOnQuotient F a d hd φ hs q).hasSum.mul_left z
  unfold datumPacketOnQuotient cuspidalDatumPacket
  simp only [sub_mul, Finset.sum_mul, mul_assoc]
  exact (h₁.sub h₂).tsum_eq

private theorem pairing_combination {S : ∀ i, CuspidalOperatorRealization F (d i)}
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) (y : H)
    {J : Type} (I : Finset J) (c : J → ℂ) (z : ℂ) (g : J → (Fin b → ℝ) → ℂ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) (ht : ∀ i, HasCompactSupport (g i)) :
    datumProfilePairing F a d hd φ y (fun u => (∑ i ∈ I, c i * g i u) - z * h u) =
      (∑ i ∈ I, c i * datumProfilePairing F a d hd φ y (g i)) - z * datumProfilePairing F a d hd φ y h := by
  let P := datumPacketOnQuotient F a d hd φ
  have hm := memLp_datumPacketOnQuotient F a d hd hS hφ hh hs
  have hn (i) := memLp_datumPacketOnQuotient F a d hd hS hφ (hg i) (ht i)
  let U := hm.toLp (P h)
  let V := fun i => (hn i).toLp (P (g i))
  have hV : ⇑(∑ i ∈ I, c i • V i) =ᵐ[dG] ∑ i ∈ I, c i • P (g i) := by
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
    exact (Lp.coeFn_smul _ _).trans ((hn i).coeFn_toLp.const_smul (c i))
  have hU : ⇑(z • U) =ᵐ[dG] z • P h := (Lp.coeFn_smul _ _).trans (hm.coeFn_toLp.const_smul z)
  have hall := (Lp.coeFn_sub _ _).trans (hV.sub hU)
  have hsum : ⇑((∑ i ∈ I, c i • V i) - z • U) =ᵐ[dG]
      P (fun u => (∑ i ∈ I, c i * g i u) - z * h u) := by
    refine hall.trans (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (packet_combination F a d hd I c z g ht hs q).symm
  rw [datumProfilePairing_eq_inner F a d hd hsum, inner_sub_right, inner_sum,
    inner_smul_right, datumProfilePairing_eq_inner F a d hd hm.coeFn_toLp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, datumProfilePairing_eq_inner F a d hd (hn i).coeFn_toLp]

/-- Testing all translated profiles gives scalar equations with positive shifts. -/
theorem isHeightHeckeSolution_datumTranslatePairing {S : ∀ i, CuspidalOperatorRealization F (d i)}
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) (y : H)
    {B : Type} [Fintype B] (u : B → ℂˣ) {p : ℕ} [Fact p.Prime] (K : PadicField p)
    (A : Eigenvalues (a + 1)) (Y : B → Fin b → ℝ)
    (he : ∀ (i : Fin (a + 2)) (g : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) g →
      HasCompactSupport g → datumProfilePairing F a d hd φ y (heightHeckeProfile u K A Y i g) = 0) :
    IsHeightHeckeSolution u A Y (datumTranslatePairing F a d hd φ y h) := by
  intro i x
  let T := fun (z w : Fin b → ℝ) => h (w - z)
  have hc (z) : ContDiff ℝ (⊤ : ℕ∞) (T z) := hh.comp (contDiff_id.sub (contDiff_const (c := z)))
  let I := Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val)
  have e := he i (T x) (hc x) (compactSupport_profile_sub hs x)
  have hcomb := pairing_combination F a d hd hS hφ (hc x) (compactSupport_profile_sub hs x) y
    I (heightHeckeWeight u K i) (standardHeckeScalar K A i) (fun s => T (x + ∑ j ∈ s, Y j))
    (fun s => hc _) (fun s => compactSupport_profile_sub hs _)
  have heq : heightHeckeProfile u K A Y i (T x) = fun w =>
      (∑ s ∈ I, heightHeckeWeight u K i s * T (x + ∑ j ∈ s, Y j) w) -
      standardHeckeScalar K A i * T x w := by
    funext w
    simp only [heightHeckeProfile, I, T, sub_sub, add_comm x]
  rw [heq, hcomb, sub_eq_zero] at e
  let q := K.canonicalTopologicalData.residueCardinality
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr
    (lt_trans Nat.zero_lt_one K.canonicalTopologicalData.residueCardinality_gt_one)
  apply mul_left_cancel₀ (show (Real.sqrt (q : ℝ) : ℂ) ^ (i.val * (a + 1 - i.val)) ≠ 0 by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))
  rw [Finset.mul_sum]
  simp only [heightHeckeWeight, standardHeckeScalar, mul_assoc] at e
  exact e

local notation "N" => (a + 1)

/-- Higher packet detection gives one continuous scalar solution, nonzero at zero,
with the supplied spectrum at almost every finite place. -/
theorem exists_continuous_heightHeckeSolution
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {l : ℕ} {n : Fin l → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hne : HasHigherPacketDetection F a W) :
    ∃ (r : ℕ) (D : Fin r → ℕ) (hD : ∑ i, (D i + 1) = N)
      (T : ∀ i, CuspidalOperatorRealization F (D i)) (x : U.Space)
      (φ : AdelicGL F N → ℂ) (h : (Fin r → ℝ) → ℂ)
      (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)),
      let f := datumTranslatePairing F a D hD φ (j x) h
      3 ≤ r ∧ (∀ i, IsTrivialOnSplitCentre (T i)) ∧ IsCuspidalDatumSection D hD T φ ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ Continuous f ∧ f 0 ≠ 0 ∧
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧
      ∀ᶠ p in cofinite, ∃ (hp : p ∉ (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional)
        (α : Eigenvalues N) (hq : ∀ j, p ∉ (Q j).exceptional) (u : ∀ j, Fin (D j + 1) → ℂˣ),
        (α : Multiset ℂˣ) = ∑ i, ((R i).spectralSystem.eigenvalues p
          (SpectralSystem.not_mem_exceptional (fun l => (R l).spectralSystem) p hp i) : Multiset ℂˣ) ∧
        (∀ l, Eigenvalues.ofTuple (u l) = (Q l).spectralSystem.eigenvalues p (hq l)) ∧
        IsHeightHeckeSolution (fun l : (Σ j, Fin (D j + 1)) => u l.1 l.2) α
          (fun l => datumHeckeShift F D p l.1) f := by
  obtain ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs, hne', hQ, hrel⟩ :=
    exists_datumProfilePairing_differenceEquations F a hj hW R hR hU hne
  refine ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs,
    continuous_datumTranslatePairing F a D hD hT hφ hh hs (j x), ?_, hQ, ?_⟩
  · simpa only [datumTranslatePairing, sub_zero] using hne'
  filter_upwards [hrel] with p hp
  obtain ⟨hp, α, hq, u, ha, hu, he⟩ := hp
  exact ⟨hp, α, hq, u, ha, hu, isHeightHeckeSolution_datumTranslatePairing F a D hD hT hφ hh hs
    (j x) _ (padicField p) _ _ he⟩

end Langlands.Global.GeneralLinearResidual
