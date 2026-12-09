import Langlands.Covering.CentralCoverEisensteinRationalCosets
import Langlands.Global.AdelicEisensteinMajorant
import Langlands.Global.AdelicEisensteinUniformHeight
import Langlands.Global.AdelicPolynomialCosetRepresentatives

/-! # A common pointwise height exponent for regular covering Eisenstein series -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth

/-- In the regular region, all parameters in a bounded coordinate set have a common
nonnegative pointwise height exponent for the covering Eisenstein series. -/
def CoverEisensteinHeightBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N : ℕ}
      (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (φ : E → ℂ), IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    HasModerateGrowth rho π φ →
    ∃ R₀ : ℝ, ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (W : Set (Fin n → ℂ)), Bornology.IsBounded W →
      ∃ R₁ : ℝ, 0 ≤ R₁ ∧ ∀ s ∈ W, r.IsRegularParameter hA hT R₀ (e s) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
          ‖eisensteinSeries hK π σ φ (e s) x‖ ≤ C * adelicHeight F G rho (π x) ^ R₁

theorem coverEisensteinHeightBound : CoverEisensteinHeightBoundStatement.{u,v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU _ hσ hjU K hK N rho hN hrho φ hφinv hφ
  let : Smooth G.X.hom := hG.smooth
  let height := adelicHeight F G rho
  have hHeightOne (g : AdelicGroupPoints F G) : 1 ≤ height g := one_le_adelicHeight F G rho hN g
  have hHeight (g : AdelicGroupPoints F G) : 0 ≤ height g := zero_le_one.trans (hHeightOne g)
  let scale : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hscale : 0 < scale := pow_pos (by exact_mod_cast hN) _
  obtain ⟨A₀, hA₀, r₀, hφnorm⟩ := hφ
  let rInd := max r₀ 0
  have hrInd : 0 ≤ rInd := le_max_right _ _
  let AInd := A₀ * (scale⁻¹) ^ r₀
  have hAInd : 0 ≤ AInd := mul_nonneg hA₀.le (Real.rpow_nonneg (inv_nonneg.mpr hscale.le) _)
  have hφheight (x : E) : ‖φ x‖ ≤ AInd * height (π x) ^ rInd := by
    have hsource : adelicSourceNorm F G rho (π x) = scale⁻¹ * height (π x) := by
      rw [show height (π x) = scale * adelicSourceNorm F G rho (π x)
        from adelicHeight_eq_scalar_mul_sourceNorm F G rho _,
        ← mul_assoc, inv_mul_cancel₀ hscale.ne', one_mul]
    refine (hφnorm x).trans ?_
    rw [hsource, Real.mul_rpow (inv_nonneg.mpr hscale.le) (hHeight _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hHeightOne _) (le_max_left _ _))
      hAInd
  obtain ⟨m, j, embedding, hstab⟩ := Chevalley.exists_line_stabilizer F G P p
    r.isCompatible.parabolic.isClosedSubgroup
  obtain ⟨B, d, hB, hd, hrep⟩ := exists_polynomial_rationalCoset_representatives
    rho embedding j hG r.isCompatible.parabolic hstab
  choose rep hrepq hreph using hrep
  let proj := parabolicRationalProjectiveEmbedding embedding j hstab
  let H (q : ParabolicRationalCosets F p) := (proj q).mulHeight
  have hH (q : ParabolicRationalCosets F p) : 0 < H q := (proj q).mulHeight_pos
  let qRep (q : ParabolicRationalCosets F p) : rationalSubgroup F G :=
    ⟨rational F G (rep q), rep q, rfl⟩
  obtain ⟨t, ht, hsum⟩ := summable_projectivization_mulHeight_rpow F (Fin (m + 1))
  have hsumQ : Summable (fun q => H q ^ (-t)) := (hsum t le_rfl).comp_injective proj.injective
  let decay := d * rInd + t
  obtain ⟨R₀, hdec⟩ := hK.exists_norm_heightPower_rational_le_projectiveHeight r hA hT hG
    embedding j hstab decay (add_nonneg (mul_nonneg hd hrInd) ht)
  refine ⟨R₀, fun n e W hW => ?_⟩
  obtain ⟨A₁, d₁, hA₁, hd₁, htrans⟩ := hK.exists_uniform_heightPower_mul_le rho hN hrho
    e.toLinearMap hW
  refine ⟨rInd + d₁, add_nonneg hrInd hd₁, fun s hs hreg => ?_⟩
  obtain ⟨A₂, hA₂, hbase⟩ := hdec n e.toLinearMap {s} isCompact_singleton (by
    rintro y rfl
    exact hreg)
  let Cφ := AInd * B ^ rInd
  let Ctw := A₁ * A₂
  have hCφ : 0 ≤ Cφ := mul_nonneg hAInd (Real.rpow_nonneg hB.le _)
  have hCtw : 0 ≤ Ctw := mul_nonneg hA₁.le hA₂.le
  have hφrep (q : ParabolicRationalCosets F p) (x : E) :
      ‖φ (σ (qRep q) * x)‖ ≤ Cφ * H q ^ (d * rInd) * height (π x) ^ rInd := by
    have hrepHeight : height (qRep q).val ≤ B * H q ^ d := by
      simpa only [qRep, adelicHeightAtLeastOne_eq hN] using hreph q
    have hmul : height (π (σ (qRep q) * x)) ≤ (B * H q ^ d) * height (π x) := by
      rw [map_mul, hσ]
      exact (adelicHeight_mul_le F G rho hN _ _).trans
        (mul_le_mul_of_nonneg_right hrepHeight (hHeight _))
    have hpow := Real.rpow_le_rpow (hHeight _) hmul hrInd
    rw [Real.mul_rpow (mul_nonneg hB.le (Real.rpow_nonneg (hH q).le _)) (hHeight _),
      Real.mul_rpow hB.le (Real.rpow_nonneg (hH q).le _), ← Real.rpow_mul (hH q).le] at hpow
    exact (hφheight _).trans ((mul_le_mul_of_nonneg_left hpow hAInd).trans_eq (by
      unfold Cφ
      ring))
  have htwist (q : ParabolicRationalCosets F p) (x : E) :
      ‖hK.heightPower (e s) (π (σ (qRep q) * x))‖ ≤
        Ctw * H q ^ (-decay) * height (π x) ^ d₁ := by
    have hparam := hbase (rep q) s (mem_singleton s)
    rw [hrepq q] at hparam
    rw [map_mul, hσ]
    refine (htrans s hs (qRep q).val (π x)).trans ?_
    refine (mul_le_mul_of_nonneg_left hparam
      (mul_nonneg hA₁.le (Real.rpow_nonneg (hHeight _) _))).trans_eq ?_
    unfold Ctw
    ring
  have hterm (q : ParabolicRationalCosets F p) (x : E) :
      ‖parameterTwist hK π φ (e s) (σ q.out * x)‖ ≤
        (Cφ * Ctw * height (π x) ^ (rInd + d₁)) * H q ^ (-t) := by
    rw [parameterTwist_eq_of_representative hK hσ hjU hφinv r.isCompatible.levi hU
      (e s) x q (qRep q) (hrepq q), parameterTwist, norm_mul]
    have hφmajorant : 0 ≤ Cφ * H q ^ (d * rInd) * height (π x) ^ rInd :=
      mul_nonneg (mul_nonneg hCφ (Real.rpow_nonneg (hH q).le _)) (Real.rpow_nonneg (hHeight _) _)
    refine (mul_le_mul (hφrep q x) (htwist q x) (norm_nonneg _) hφmajorant).trans_eq ?_
    calc
      _ = Cφ * Ctw * (height (π x) ^ rInd * height (π x) ^ d₁) *
            (H q ^ (d * rInd) * H q ^ (-decay)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le (hHeightOne _)), ← Real.rpow_add (hH q),
          show d * rInd + -decay = -t by dsimp [decay]; ring]
  refine ⟨Cφ * Ctw * ∑' q, H q ^ (-t), ?_, fun x => ?_⟩
  · exact mul_nonneg (mul_nonneg hCφ hCtw) (tsum_nonneg fun q => Real.rpow_nonneg (hH q).le _)
  · have hmajorant := hsumQ.mul_left (Cφ * Ctw * height (π x) ^ (rInd + d₁))
    have hnorm := Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => hterm q x) hmajorant
    unfold eisensteinSeries
    refine (norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum (fun q => hterm q x) hmajorant).trans_eq ?_)
    rw [tsum_mul_left]
    ring

end Langlands.Covering.CentralCover
