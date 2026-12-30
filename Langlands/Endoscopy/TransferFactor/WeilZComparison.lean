import Langlands.Endoscopy.TransferFactor.WeilZImage
import Langlands.Endoscopy.TransferFactor.WeilInnerIndependenceProof

/-! # Uniqueness of the lifts of a witnessed pair and freedom of cochain -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.ZTransferData

open Langlands.Endoscopy.TransferFactor.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G G' H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
  {u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
  {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G' (CommAlgCat.of F F)}
  {c c' b b' : QuasiSplitChoice F K L G H} {U V : CommGroupScheme (Spec (CommRingCat.of F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffineHom G'.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The image of the central difference of two cochains in the cover lies in
any preimage torus. -/
private theorem central_coordinate (hG : IsConnectedReductive G)
    (a : AlgebraicFundamentalGroup.Choice F G)
    {v v' : (K ≃ₐ[F] K) → affinePoints a.cover (CommAlgCat.of F K)}
    (hv : IsInnerTwistCochain F K a ψ v) (hv' : IsInnerTwistCochain F K a ψ v')
    (σ : K ≃ₐ[F] K) : ∃ t, scTorusPoints F K a t = v' σ * (v σ)⁻¹ := by
  have hm : coverPoints F K a (v' σ * (v σ)⁻¹) ∈ (torusPoints F K a).range := by
    apply mem_torusPoints_of_commute hG a
    intro t
    let x := torusPoints F K a t
    let m := coverPoints F K a (v σ)
    let n := coverPoints F K a (v' σ)
    have he : n * (m⁻¹ * x * m) * n⁻¹ = m * (m⁻¹ * x * m) * m⁻¹ :=
      (hv' σ _).symm.trans (hv σ _)
    rw [map_mul, map_inv]
    change n * m⁻¹ * x = x * (n * m⁻¹)
    calc n * m⁻¹ * x = n * (m⁻¹ * x * m) * n⁻¹ * (n * m⁻¹) := by group
      _ = _ := by rw [he]; group
  obtain ⟨t, ht⟩ := hm
  exact exists_scTorusPoints_eq F K a _ _ ht.symm

/-- Replace a cochain realizing the fixed twist by any other. The differences
of the two torus coordinates cancel in the quotient by the antidiagonal centre. -/
theorem change_cochain [CharZero F] (v : AbsoluteValue F ℝ)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    {r : ℂ} (hu' : IsInnerTwistCochain F K a₀ ψ u')
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH γG γH' γG' r) :
    IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u'
      γH γG γH' γG' r := by
  obtain ⟨c, b, U, l, m, hc, rfl⟩ := hr
  have hc' : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u' γH γH' γG γG'
      c b l m := by
    refine ⟨hu', hc.quotient, hc.choice, hc.choice', ?_⟩
    obtain ⟨w, a, κ, ⟨z, hz, ⟨h, h', x, x', hh, hh', hx⟩, he⟩, hs, hw⟩ := hc.deltaIIIOne
    have hu := hc.twist
    choose y hy using central_coordinate hd.reductive (sc a₀ c) hu hu'
    choose y' hy' using central_coordinate hd.reductive (sc a₀ b) hu hu'
    refine ⟨w, a, κ, ⟨z, hz, ⟨h, h', fun σ => y σ * x σ, fun σ => y' σ * x' σ,
      hh, hh', ?_⟩, he⟩, hs, hw⟩
    intro σ
    have hcentral := cochain_difference hd.reductive a₀ hu hu' σ
    have hcomm := Subgroup.mem_center_iff.mp hcentral
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, hy, (hx σ).1, ← mul_assoc, ← mul_assoc, ← hcomm h]
      group
    · rw [map_mul, hy', (hx σ).2.1, ← mul_assoc, ← mul_assoc, ← hcomm h']
      group
    · have hk : (pts K l (y σ))⁻¹ * pts K m (y' σ) = 1 := by
        rw [← map_inv]
        refine (hc.quotient.kernel _ _).mpr ⟨⟨_, hcentral⟩, ?_, hy' σ⟩
        rw [map_inv, show affinePointsTarget _ (sc a₀ c).scInclusion (CommAlgCat.of F K)
          (y σ) = _ from hy σ]
      rw [(hx σ).2.2, map_mul, map_mul, mul_inv_rev]
      change _ = (pts K l (x σ))⁻¹ * (pts K l (y σ))⁻¹ * (pts K m (y' σ) * pts K m (x' σ))
      rw [mul_assoc, ← mul_assoc (pts K l (y σ))⁻¹, hk, one_mul]
  refine ⟨c, b, U, l, m, hc', ?_⟩
  exact independence_of_pullback v hd hreg hreg' hc hc' (dual_pullback hd hc hc')

/-- The cover conjugator from one side of a witnessed relative factor pins down
any matching lift in the same fibre. -/
theorem unique_lift {Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom Q.X.hom]
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G'} {p : G' ⟶ Q}
    (hz : IsZExtension i p) {g : affinePoints Q (CommAlgCat.of F F)}
    (hg : IsStronglyRegularPoint F K g)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (h : affinePoints a₀.cover (CommAlgCat.of F K))
    (hh : coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (sc a₀ c) (GaloisPoint.extend F K c.torus.toGrp c.image))
    (hγ : affinePointsTarget G' p (CommAlgCat.of F F) γG = g)
    (hγ' : affinePointsTarget G' p (CommAlgCat.of F F) γG' = g)
    (hm : IsImage dG dH ℓ ψ γH γG') : γG = γG' := by
  have hreg := (regular_lift hz hγ hg).1
  have ht := centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image h hh
  have hr := isStronglyRegularPoint_imageInG a₀ c ht
  obtain ⟨S, TH, iS, iH, f, δ, x, hf, hδ, hx⟩ := hm
  have hiH : IsMaximalTorus iH := by
    obtain ⟨_, _, gH, eH, _, heH, _⟩ := hf
    exact conjugatingIsoMaximalTorus F K H hd.reductiveH dH TH iH gH eH heH
  obtain ⟨y, hy⟩ := conjugate_image D q a₀ dsc dG dH ℓ pair art jH s₀ sH hd hr hc hiH hf hδ rfl
  have h₀ : coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
      GaloisPoint.extend F K G c.imageInG := hh.trans (extend_imageInG a₀ c).symm
  apply eq_of_conj hz hγ hγ' hg (ψ.symm (x⁻¹ * y * coverPoints F K a₀ h))
  apply ψ.injective
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  calc _ = x⁻¹ * (y * (coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) *
          (coverPoints F K a₀ h)⁻¹) * y⁻¹) * x := by group
    _ = _ := by rw [h₀, hy, ← hx]; group

end Langlands.Endoscopy.TransferFactor.Weil.ZTransferData
