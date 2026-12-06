import Langlands.Shimura.Unitary.HarrisBallOrbitIntegral
import Langlands.Shimura.Unitary.HarrisBallSphericalProfile
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact

/-! # Ball orbit integrals for the archimedean norm-one group -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "n" => r + 1
local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => signatureMatrix n r
local notation "G" => HarrisUnitaryGroup n I d
local notation "Gd" => HarrisUnitaryGroup n Unit ()
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "σd" => harrisArchimedeanInvolution n Unit ()
local notation "K" => harrisUnitaryCompact n I d
local notation "Kd" => harrisUnitaryCompact n Unit ()

private def projectDistinguished : G →ₜ* Gd := by
  let e : (I → B) →* (Unit → B) :=
    (Pi.constMonoidHom Unit B).comp (Pi.evalMonoidHom (fun _ : I => B) d)
  let T := (Units.map e).comp (HarrisUnitaryGroup n I d).subtype
  have he : Continuous e := continuous_pi fun _ => continuous_apply d
  have hT : Continuous T := (he.units_map e).comp continuous_subtype_val
  refine ⟨T.codRestrict _ ?_, hT.subtype_mk _⟩
  intro g
  apply ((σd).mem_unitary_iff (T g)).mpr
  funext u
  have hd := congrFun (((σ).mem_unitary_iff g.val).mp g.property) d
  change g.val.val d * (harrisSignature («n» := n) (d := d) d * star (g.val.val d) *
    harrisSignature («n» := n) (d := d) d) = 1 at hd
  change g.val.val d * (harrisSignature («n» := n) (d := ()) () * star (g.val.val d) *
    harrisSignature («n» := n) (d := ()) ()) = 1
  simpa only [harrisSignature, ite_true] using hd

private def insertDistinguished : Gd →ₜ* G := by
  let e : (Unit → B) →* (I → B) :=
    (MonoidHom.mulSingle (fun _ : I => B) d).comp (Pi.evalMonoidHom (fun _ : Unit => B) ())
  let T := (Units.map e).comp (HarrisUnitaryGroup n Unit ()).subtype
  have he : Continuous e := (continuous_mulSingle d).comp (continuous_apply ())
  have hT : Continuous T := (he.units_map e).comp continuous_subtype_val
  refine ⟨T.codRestrict _ ?_, hT.subtype_mk _⟩
  intro g
  apply ((σ).mem_unitary_iff (T g)).mpr
  funext i
  have hd := congrFun (((σd).mem_unitary_iff g.val).mp g.property) ()
  change g.val.val () * (harrisSignature («n» := n) (d := ()) () * star (g.val.val ()) *
    harrisSignature («n» := n) (d := ()) ()) = 1 at hd
  by_cases hi : i = d
  · subst i
    change (Pi.mulSingle d (g.val.val ()) : I → B) d *
      (harrisSignature («n» := n) (d := d) d * star ((Pi.mulSingle d (g.val.val ()) : I → B) d) *
        harrisSignature («n» := n) (d := d) d) = 1
    simpa [harrisSignature] using hd
  · change (Pi.mulSingle d (g.val.val ()) : I → B) i *
      (harrisSignature («n» := n) (d := d) i * star ((Pi.mulSingle d (g.val.val ()) : I → B) i) *
        harrisSignature («n» := n) (d := d) i) = 1
    rw [Pi.mulSingle_eq_of_ne hi]
    simpa only [star_one, mul_one, one_mul] using harrisSignature_sq («n» := n) (d := d) i

private theorem projectDistinguished_insertDistinguished (g : Gd) :
    projectDistinguished (d := d) (insertDistinguished (d := d) g) = g := by
  apply Subtype.ext
  apply Units.ext
  funext u
  cases u
  exact Pi.mulSingle_eq_same _ _

private theorem mem_unitaryCompact_projectDistinguished (g : G)
    (hg : projectDistinguished g ∈ Kd) : g ∈ K := by
  apply (mem_harrisUnitaryCompact_iff g).mpr
  intro i
  by_cases hi : i = d
  · subst i
    exact (mem_harrisUnitaryCompact_iff (projectDistinguished g)).mp hg ()
  · have he := congrFun (((σ).mem_unitary_iff g.val).mp g.property) i
    change g.val.val i * (harrisSignature («n» := n) (d := d) i *
      star (g.val.val i) * harrisSignature («n» := n) (d := d) i) = 1 at he
    simpa [harrisSignature, hi, signatureMatrix_self] using he

/-- The orbit map of the negative coordinate line in the distinguished
factor of the full archimedean unitary group. -/
def harrisUnitaryBallOrbit (g : G) : HarrisNegativeBall r :=
  projectDistinguished g • harrisBallOrigin r

theorem harrisUnitaryBallOrbit_val (g : G) :
    (harrisUnitaryBallOrbit g).val = harrisBallCoordinates (harrisUnitaryComponent d g, 0) := rfl

theorem surjective_harrisUnitaryBallOrbit :
    Function.Surjective (harrisUnitaryBallOrbit (r := r) (d := d)) := by
  intro z
  refine ⟨insertDistinguished (harrisBallSection Unit () z), ?_⟩
  unfold harrisUnitaryBallOrbit
  rw [projectDistinguished_insertDistinguished, harrisBallSection_smul_origin]

theorem isCompact_preimage_harrisUnitaryBallQuarter :
    IsCompact {g : G | (harrisUnitaryBallOrbit g).val ∈ ballQuarterSet r} := by
  let Q : Set (HarrisNegativeBall r) := Subtype.val ⁻¹' ballQuarterSet r
  have hQ : IsCompact Q := by
    apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' Q = ballQuarterSet r from
      image_preimage_eq_of_subset (by
        intro z hz
        exact ⟨⟨z, ballQuarterSet_subset hz⟩, rfl⟩)]
    exact isCompact_ballQuarterSet
  let j : HarrisNegativeBall r → G := fun z => insertDistinguished (harrisBallSection Unit () z)
  have hj : Continuous j :=
    insertDistinguished.continuous.comp (continuous_harrisBallSection (I := Unit) (d := ()))
  have horb (z : HarrisNegativeBall r) : harrisUnitaryBallOrbit (j z) = z := by
    unfold j harrisUnitaryBallOrbit
    rw [projectDistinguished_insertDistinguished, harrisBallSection_smul_origin]
  have he : {g : G | (harrisUnitaryBallOrbit g).val ∈ ballQuarterSet r} =
      (fun p : HarrisNegativeBall r × G => j p.1 * p.2) '' (Q ×ˢ (K : Set G)) := by
    ext g
    constructor
    · intro hg
      let z := harrisUnitaryBallOrbit g
      let k := (j z)⁻¹ * g
      have hk : k ∈ K := by
        apply mem_unitaryCompact_projectDistinguished
        rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff]
        change projectDistinguished ((j z)⁻¹ * g) • harrisBallOrigin r = _
        rw [map_mul, map_inv, mul_smul]
        change (projectDistinguished (j z))⁻¹ • z = _
        have hzo : projectDistinguished (j z) • harrisBallOrigin r = z := horb z
        exact (congrArg (fun w : HarrisNegativeBall r => (projectDistinguished (j z))⁻¹ • w)
          hzo.symm).trans (inv_smul_smul (projectDistinguished (j z)) (harrisBallOrigin r))
      exact ⟨(z, k), ⟨hg, hk⟩, mul_inv_cancel_left (j z) g⟩
    · rintro ⟨⟨z, k⟩, ⟨hz, hk⟩, rfl⟩
      have hkd : projectDistinguished k ∈ Kd :=
        (mem_harrisUnitaryCompact_iff (projectDistinguished k)).mpr fun u => by
          cases u
          exact (mem_harrisUnitaryCompact_iff k).mp hk d
      have hs : projectDistinguished k • harrisBallOrigin r = harrisBallOrigin r := by
        apply MulAction.mem_stabilizer_iff.mp
        rw [← harrisUnitaryCompact_eq_ballStabilizer]
        exact hkd
      change (harrisUnitaryBallOrbit (j z * k)).val ∈ ballQuarterSet r
      unfold harrisUnitaryBallOrbit
      rw [map_mul, mul_smul, hs]
      change (harrisUnitaryBallOrbit (j z)).val ∈ ballQuarterSet r
      rw [horb z]
      exact hz
  rw [he]
  have hcont : Continuous fun p : HarrisNegativeBall r × G => j p.1 * p.2 :=
    (hj.comp continuous_fst).mul continuous_snd
  exact (hQ.prod (isCompact_harrisUnitaryCompact («n» := n) (d := d))).image hcont

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)] [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableMul₂ (HarrisUnitaryGroup (r + 1) I d)] [MeasurableInv (HarrisUnitaryGroup (r + 1) I d)]

/-- Pulling the rank-one spherical profile back along the inverse ball
orbit gives finite moments for two-sided Haar measure on the unitary group. -/
theorem lintegral_harrisUnitaryBallSphericalProfile_lt_top
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SFinite μ]
    (i : Fin r) {p : ℝ} (hp : 2 < p) :
    (∫⁻ g, harrisBallSphericalProfile i (harrisUnitaryBallOrbit g⁻¹).val ^ p ∂μ) < ⊤ := by
  let M := harrisUnitaryComponent («n» := n) (d := d) d
  have hM (g : G) : star (M g) * J * M g = J :=
    harrisUnitaryMatrix_preserves_signature (I := Unit) (d := ()) (projectDistinguished g)
  have ht (z : Fin r → ℂ) (hz : z ∈ harrisNegativeBallSet r) :
      ∃ g : G, harrisBallCoordinates (M g, 0) = z := by
    obtain ⟨g, hg⟩ := surjective_harrisUnitaryBallOrbit (d := d) ⟨z, hz⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  change (∫⁻ g, harrisBallSphericalProfile i (harrisBallCoordinates (M g⁻¹, 0)) ^ p ∂μ) < ⊤
  have hmeas : Measurable (fun z => harrisBallSphericalProfile i z ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_harrisBallSphericalProfile i)
  rw [lintegral_ballOrbit_inv_eq μ M hM (fun a b =>
    ((continuous_apply b).comp ((continuous_apply a).comp
      (continuous_harrisUnitaryComponent («n» := n) (d := d) d))).measurable) ht hmeas]
  exact ENNReal.mul_lt_top (ballOrbitConstant_lt_top μ M isCompact_preimage_harrisUnitaryBallQuarter)
    (lintegral_harrisBallSphericalProfile_rpow_lt_top i hp)

end Langlands.Shimura
