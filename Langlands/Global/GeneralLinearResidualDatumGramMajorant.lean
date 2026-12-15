import Langlands.Analysis.HeightShiftAtom
import Langlands.Global.GeneralLinearResidualDatumClassMatch
import Langlands.Global.GeneralLinearResidualDatumExponentialPairing

/-! # A spectral upper bound for translates of a packet -/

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
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke

section Majorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A single finite measure controls all finite sums of translates. Its exponents have
bounded real parts and reflection symmetry, and all its atoms satisfy `P` up to reordering. -/
def HasHeightShiftMajorant {r : ℕ} (v : (Fin r → ℝ) → E) (P : (Fin r → ℂ) → Prop) : Prop :=
  ∃ (ν : Measure (Fin r → ℂ)) (R : ℝ), IsFiniteMeasure ν ∧
    (∀ᵐ z ∂ν, HasHeightReflection z) ∧ (∀ᵐ z ∂ν, ∀ i, |(z i).re| ≤ R) ∧
    (∀ z, ν {z} ≠ 0 → ∀ e : Equiv.Perm (Fin r), P (z ∘ e)) ∧
    ∀ (I : Finset (Fin r → ℝ)) (c : (Fin r → ℝ) → ℂ),
      ‖∑ y ∈ I, c y • v y‖ ^ 2 ≤ ∫ z, ‖∑ y ∈ I, c y * heightShiftCharacter y z‖ ^ 2 ∂ν

theorem HasHeightShiftMajorant.of_pairing {r : ℕ} {v : (Fin r → ℝ) → E}
    {P : (Fin r → ℂ) → Prop} (h : HasHeightShiftMajorant v P) {s : Fin r → ℂ} (x : E)
    (he : ∀ y, ⟪x, v y⟫_ℂ = heightShiftCharacter y s) : P s := by
  obtain ⟨ν, R, hν, hr, hb, ha, hbound⟩ := h
  have hsq : HasBoundedSquareEvaluation ν (heightShiftAlgebra r) s := by
    refine ⟨‖x‖ ^ 2, fun f hf => ?_⟩
    change f ∈ Submodule.span ℂ (Set.range (@heightShiftCharacter r)) at hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have heq : ∑ y ∈ c.support, c y * heightShiftCharacter y s =
        ⟪x, ∑ y ∈ c.support, c y • v y⟫_ℂ := by
      simp only [inner_sum, inner_smul_right, he]
    rw [heq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hbound c.support c) (sq_nonneg _)
  obtain ⟨z, e, rfl, hz⟩ := hsq.heightShift_atom hr hb
  exact ha z hz e

end Majorant

variable {S : ∀ i, CuspidalOperatorRealization F (d i)}

/-- The incomplete Eisenstein series for the projected translate of the profile,
as a vector on the norm-one quotient. -/
def projectedDatumPacket (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hφ : IsCuspidalDatumSection d hd S φ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (y : Fin b → ℝ) : Lp ℂ 2 dG :=
  let x := cuspidalDatumCentreProjection d y
  (memLp_datumPacketOnQuotient F a d hd hS hφ (hh.comp (contDiff_id.sub (contDiff_const (c := x))))
    (compactSupport_profile_sub hs x)).toLp _

/-- A Gram estimate only for packets with at least three blocks. No discrete summand
or presentation of its inducing data enters the estimate. -/
def HasHigherDatumGramMajorants : Prop :=
  ∀ (r : ℕ) (D : Fin r → ℕ) (hD : ∑ i, (D i + 1) = a + 1)
    (T : ∀ i, CuspidalOperatorRealization F (D i)), 3 ≤ r →
    ∀ (hT : ∀ i, IsTrivialOnSplitCentre (T i)) (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)),
    (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
    ∀ (φ : AdelicGL F (a + 1) → ℂ) (hφ : IsCuspidalDatumSection D hD T φ)
      (k : (Fin r → ℝ) → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (ht : HasCompactSupport k),
      HasHeightShiftMajorant (projectedDatumPacket F a D hD hT hφ hk ht)
        (fun s => HasResidualSpehShape F D (datumNormTwists F T s))

local notation "N" => (a + 1)

theorem speh_of_higherDatumGramMajorants (hG : HasHigherDatumGramMajorants F a)
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {l : ℕ} {n : Fin l → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hne : HasHigherPacketDetection F a W) :
    HasResidualSpehShape F n V := by
  obtain ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs, _, _, hQ, s, hExp, e, he⟩ :=
    exists_datumNormTwists_class_match F a hj hW R hR hU hne
  obtain ⟨k, hk, ht, heq⟩ := exists_normalized_datumProfilePairing F a D hD hT hφ
    ⟨h, hh, hs, fun _ => rfl⟩ hExp
  have hmajor := hG r D hD T hr hT Q hQ φ hφ k hk ht
  have hspeh : HasResidualSpehShape F D (datumNormTwists F T s) := by
    apply hmajor.of_pairing (s := s) (canonicalNormOnePullback hGL (j x))
    intro y
    refine Eq.trans ?_ (heq y)
    exact (datumProfilePairing_eq_inner F a D hD (φ := φ)
      (h := fun w => k (w - cuspidalDatumCentreProjection D y))
      (u := projectedDatumPacket F a D hD hT hφ hk ht y) (memLp_datumPacketOnQuotient F a D hD hT hφ
        (hk.comp (contDiff_id.sub (contDiff_const (c := cuspidalDatumCentreProjection D y))))
        (compactSupport_profile_sub ht _)).coeFn_toLp (j x)).symm
  obtain ⟨m, t, A, hm, hA, hclasses⟩ := hspeh
  refine ⟨m, t, A, hm, hA, Eq.trans ?_ hclasses⟩
  let c (i : Fin r) : PositiveRankCuspidalClass F := ⟨D i, (datumNormTwists F T s i).isoClass⟩
  have he' : (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) = c ∘ e := funext he
  rw [he', ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The pair continuation and the upper bounds for higher shifted packets suffice
for the full residual Speh datum assertion. -/
theorem residualSpehDatum_of_datumGramMajorants
    (hc : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)],
      HasEqualPairContinuation F)
    (hg : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (a : ℕ),
      HasHigherDatumGramMajorants F a) : GeneralLinearResidualSpehDatumStatement := by
  apply residualSpehDatum_of_higherPacketDetection hc
  intro F _ _ _ a W U j hj hW _ hne l n hn V R hR hU
  exact speh_of_higherDatumGramMajorants F a (hg F a) hj hW R hR hU hne

end Langlands.Global.GeneralLinearResidual
