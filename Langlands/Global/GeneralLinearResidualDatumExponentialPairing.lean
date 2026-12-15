import Langlands.Global.GeneralLinearResidualDatumCentredExponent

/-! # Realization of a height eigenfunction by one packet profile -/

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

variable {k : (Fin b → ℝ) → ℂ} {S : ∀ i, CuspidalOperatorRealization F (d i)}
  (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d hd S φ)

omit [CompactSpace (AdeleQuotient F)] in
private theorem packet_linear (hs : HasCompactSupport h) (ht : HasCompactSupport k)
    (c z : ℂ) (q : Q₁) : datumPacketOnQuotient F a d hd φ (fun w => c * h w + z * k w) q =
      c * datumPacketOnQuotient F a d hd φ h q + z * datumPacketOnQuotient F a d hd φ k q := by
  have h₁ := (summable_datumPacketOnQuotient F a d hd φ hs q).hasSum.mul_left c
  have h₂ := (summable_datumPacketOnQuotient F a d hd φ ht q).hasSum.mul_left z
  unfold datumPacketOnQuotient cuspidalDatumPacket
  simp only [add_mul, mul_assoc]
  exact (h₁.add h₂).tsum_eq

include hS hφ in
theorem datumProfilePairing_linear (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (ht : HasCompactSupport k) (y : H) (c z : ℂ) :
    datumProfilePairing F a d hd φ y (fun w => c * h w + z * k w) =
      c * datumProfilePairing F a d hd φ y h + z * datumProfilePairing F a d hd φ y k := by
  let P := datumPacketOnQuotient F a d hd φ
  have hm := memLp_datumPacketOnQuotient F a d hd hS hφ hh hs
  have hn := memLp_datumPacketOnQuotient F a d hd hS hφ hk ht
  let U := hm.toLp (P h)
  let V := hn.toLp (P k)
  have hU : ⇑(c • U) =ᵐ[dG] c • P h := (Lp.coeFn_smul _ _).trans (hm.coeFn_toLp.const_smul c)
  have hV : ⇑(z • V) =ᵐ[dG] z • P k := (Lp.coeFn_smul _ _).trans (hn.coeFn_toLp.const_smul z)
  have hsum : ⇑(c • U + z • V) =ᵐ[dG] P (fun w => c * h w + z * k w) := by
    refine ((Lp.coeFn_add _ _).trans (hU.add hV)).trans (ae_of_all _ fun q => ?_)
    exact (packet_linear F a d hd hs ht c z q).symm
  rw [datumProfilePairing_eq_inner F a d hd hsum, inner_add_right, inner_smul_right,
    inner_smul_right, datumProfilePairing_eq_inner F a d hd hm.coeFn_toLp,
    datumProfilePairing_eq_inner F a d hd hn.coeFn_toLp]

/-- A function represented by translating a single smooth compactly supported profile. -/
def IsDatumProfilePairing (φ : AdelicGL F (a + 1) → ℂ) (y : H) (g : (Fin b → ℝ) → ℂ) : Prop :=
  ∃ h : (Fin b → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
    ∀ x, datumTranslatePairing F a d hd φ y h x = g x

variable {y : Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F)))}
  {u v : (Fin b → ℝ) → ℂ}

include hS hφ in
theorem IsDatumProfilePairing.linear (hu : IsDatumProfilePairing F a d hd φ y u)
    (hv : IsDatumProfilePairing F a d hd φ y v) (c z : ℂ) :
    IsDatumProfilePairing F a d hd φ y (fun x => c * u x + z * v x) := by
  obtain ⟨h, hh, hs, hu⟩ := hu
  obtain ⟨k, hk, ht, hv⟩ := hv
  refine ⟨fun w => c * h w + z * k w, (contDiff_const.mul hh).add (contDiff_const.mul hk),
    (hs.mul_left (f := fun _ => c)).add (ht.mul_left (f := fun _ => z)), fun x => ?_⟩
  dsimp only
  rw [← hu x, ← hv x]
  exact datumProfilePairing_linear F a d hd hS hφ (hh.comp (contDiff_id.sub (contDiff_const (c := x))))
    (compactSupport_profile_sub hs x) (hk.comp (contDiff_id.sub (contDiff_const (c := x))))
    (compactSupport_profile_sub ht x) y c z

omit [CompactSpace (AdeleQuotient F)] in
theorem IsDatumProfilePairing.translate (hu : IsDatumProfilePairing F a d hd φ y u) (z : Fin b → ℝ) :
    IsDatumProfilePairing F a d hd φ y (fun x => u (x + z)) := by
  obtain ⟨h, hh, hs, hu⟩ := hu
  refine ⟨fun w => h (w - z), hh.comp (contDiff_id.sub contDiff_const),
    compactSupport_profile_sub hs z, fun x => ?_⟩
  dsimp only
  rw [← hu]
  simp only [datumTranslatePairing, sub_add_eq_sub_sub]

include hS hφ in
theorem IsDatumProfilePairing.span (hu : IsDatumProfilePairing F a d hd φ y u)
    (hv : v ∈ heightTranslateSpan u) : IsDatumProfilePairing F a d hd φ y v := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z, rfl⟩ := hw
    simpa only [sub_eq_add_neg] using hu.translate F a d hd (-z)
  | zero => simpa [Pi.zero_def] using hu.linear F a d hd hS hφ hu 0 0
  | add v w _ _ hv hw => simpa [Pi.add_def] using hv.linear F a d hd hS hφ hw 1 1
  | smul c v _ hv => simpa [Pi.smul_def] using hv.linear F a d hd hS hφ hu c 0

include hS hφ in
/-- Realize the exponential on the projected height plane, normalized to one at zero. -/
theorem exists_normalized_datumProfilePairing (hu : IsDatumProfilePairing F a d hd φ y u)
    {s : Fin b → ℂ} (he : HasDatumHeightExponent d u s) :
    ∃ k : (Fin b → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k ∧
      ∀ w, datumTranslatePairing F a d hd φ y k (cuspidalDatumCentreProjection d w) =
        Complex.exp (-(∑ i, s i * w i)) := by
  obtain ⟨g, hg, _, hgne, hge⟩ := he.exists_eigenfunction
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hgne
  change g x ≠ 0 at hx
  have hv := (hu.span F a d hd hS hφ hg).translate F a d hd x
  obtain ⟨k, hk, ht, hkw⟩ := hv.linear F a d hd hS hφ hu (g x)⁻¹ 0
  refine ⟨k, hk, ht, fun w => ?_⟩
  simp only [hkw]
  rw [add_comm _ x, hge, zero_mul, add_zero, mul_left_comm, inv_mul_cancel₀ hx, mul_one]

end Langlands.Global.GeneralLinearResidual
