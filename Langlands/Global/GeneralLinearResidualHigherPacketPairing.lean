import Langlands.Global.GeneralLinearResidualBlockSwapDetectionReduction
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingProof

/-! # A single detecting profile on the norm-one quotient -/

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

private theorem exists_generator_pairing {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {j : X →ₗ[ℂ] Y} {W : Submodule ℂ Y} (hj : (LinearMap.range j).topologicalClosure = W)
    {s : Set Y} (hne : ∃ y ∈ W, ∃ v ∈ (Submodule.span ℂ s).topologicalClosure, ⟪v, y⟫_ℂ ≠ 0) :
    ∃ x : X, ∃ z ∈ s, ⟪j x, z⟫_ℂ ≠ 0 := by
  obtain ⟨y, hy, v, hv, hne⟩ := hne
  by_contra! h
  apply hne
  rw [← hj] at hy
  refine closure_minimal (s := (LinearMap.range j : Set Y))
    (t := {y | ⟪v, y⟫_ℂ = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hy
  rintro _ ⟨x, rfl⟩
  have hs : Submodule.span ℂ s ≤ (ℂ ∙ j x)ᗮ :=
    Submodule.span_le.mpr fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h x w hw)
  have hmem : j x ∈ (Submodule.span ℂ s).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    exact (Submodule.mem_orthogonal' _ _).mpr fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hw)
  exact (Submodule.mem_orthogonal _ _).mp hmem v hv

variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)

/-- The incomplete Eisenstein series evaluated on norm-one representatives. -/
def datumPacketOnQuotient (φ : AdelicGL F (a + 1) → ℂ) (h : (Fin b → ℝ) → ℂ) (q : Q₁) : ℂ :=
  cuspidalDatumPacket d hd φ h (adelicHomeomorph F (a + 1) q.out.val)

/-- Pair the pulled-back vector with a packet, linearly in the packet. -/
def datumProfilePairing (φ : AdelicGL F (a + 1) → ℂ) (y : H) (h : (Fin b → ℝ) → ℂ) : ℂ :=
  ∫ q, ⟪(canonicalNormOnePullback hGL y) q, datumPacketOnQuotient F a d hd φ h q⟫_ℂ ∂dG

variable {φ : AdelicGL F (a + 1) → ℂ} {h : (Fin b → ℝ) → ℂ}

omit [CompactSpace (AdeleQuotient F)] in
private theorem pullback_datumPacket_ae {f : ContinuousRationalFunctions F (a + 1)} {z : H}
    (hf : ∀ g, ContinuousRationalFunctions.evaluate F (a + 1) f g = cuspidalDatumPacket d hd φ h g)
    (hz : IsCanonicalGeneralLinearFormClass F a z f) :
    ⇑(canonicalNormOnePullback hGL z) =ᵐ[dG] datumPacketOnQuotient F a d hd φ h := by
  refine (canonicalNormOnePullback_ae hGL z).trans ?_
  rw [coe_canonicalNormOneQuotientHomeomorph]
  refine (normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass hz).trans ?_
  exact Filter.Eventually.of_forall fun _ => hf _

omit [CompactSpace (AdeleQuotient F)] in
theorem datumProfilePairing_eq_inner {u : Lp ℂ 2 dG}
    (hu : ⇑u =ᵐ[dG] datumPacketOnQuotient F a d hd φ h) (y : H) :
    datumProfilePairing F a d hd φ y h = ⟪canonicalNormOnePullback hGL y, u⟫_ℂ := by
  rw [datumProfilePairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with q hq
  exact congrArg (fun w : ℂ => ⟪(canonicalNormOnePullback hGL y) q, w⟫_ℂ) hq.symm

/-- Every smooth compact profile gives an actual square-integrable packet. -/
theorem memLp_datumPacketOnQuotient {S : ∀ i, CuspidalOperatorRealization F (d i)}
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) :
    MemLp (datumPacketOnQuotient F a d hd φ h) 2 dG := by
  obtain ⟨f, z, _, _, hf, hz, _⟩ := generalLinearCuspidalDatumPacketUnfolding F a b d hd S hS φ h hφ hh hs
  exact (Lp.memLp (canonicalNormOnePullback hGL z)).ae_eq (pullback_datumPacket_ae F a d hd hf hz)

set_option maxHeartbeats 4500000 in
/-- A nonzero pairing of the closed spaces can be witnessed by a single
algebraic vector and one packet with a smooth compact profile. -/
theorem exists_datumProfilePairing_of_higherPacketDetection
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j) (hne : HasHigherPacketDetection F a W) :
    ∃ (k : ℕ) (n : Fin k → ℕ) (hn : ∑ i, (n i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (n i)) (x : U.Space)
      (ψ : AdelicGL F (a + 1) → ℂ) (f : (Fin k → ℝ) → ℂ),
      3 ≤ k ∧ (∀ i, IsTrivialOnSplitCentre (S i)) ∧ IsCuspidalDatumSection n hn S ψ ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ datumProfilePairing F a n hn ψ (j x) f ≠ 0 := by
  obtain ⟨k, n, hn, S, hk, hS, hdet⟩ := hne
  unfold cuspidalDatumPacketSpace at hdet
  have hex := exists_generator_pairing (j := j) hj.2.2.2.1 hdet
  obtain ⟨x, z, ⟨ψ, f, u, hψ, hf, hs, hu, hz⟩, hx⟩ := hex
  refine ⟨k, n, hn, S, x, ψ, f, hk, hS, hψ, hf, hs, ?_⟩
  rw [datumProfilePairing_eq_inner F a n hn (pullback_datumPacket_ae F a n hn hu hz),
    (canonicalNormOnePullback hGL).inner_map_map]
  exact hx

end Langlands.Global.GeneralLinearResidual
