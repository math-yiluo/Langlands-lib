import Langlands.Endoscopy.TwistedTransferFactor.SourceInvariant
import Langlands.Endoscopy.TwistedTransferFactor.TransporterProof
import Langlands.Endoscopy.LocalDuality.ZExtensionRefinementProof

/-! # Twisted conjugacy, total boundaries and abelianization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer GaloisPointComparison TransferFactor Principal
open private Langlands.Endoscopy.LocalDuality.pointOrbit from
  Langlands.Endoscopy.LocalDuality.ZExtensionRefinementProof
open private SourceTorus.torus_injective from
  Langlands.Endoscopy.TwistedTransferFactor.TransporterProof

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p q : rationalPoints G}

local notation "K" => AlgebraicClosure F

private theorem bar_fixed (σ : GaloisSide F) (x : rationalPoints G) :
    σ • barPoint x = barPoint x := by
  unfold barPoint
  rw [baseChangeCoeffEquiv_rationalExtend]
  exact GaloisPoint.conjugate_extend F K G σ _

private theorem bar_inv (h : rationalPoints G) : barPoint h⁻¹ = (barPoint h)⁻¹ := by
  rw [barPoint, barPoint, map_inv, map_inv]

private theorem rational_carries (α : G ≅ G) (p h : rationalPoints G) :
    Carries α p ((rationalTwist α).conj h p) (barPoint h) :=
  ((transporter α p).2.1 _ _).mpr (StableRepresentatives.conj_ext α h p).symm

namespace SourceTorus
variable (B : SourceTorus α p)
local notation "ι" => torusPoints F K B.A
local notation "j" => scTorusPoints F K B.A
local notation "r" => coverPoints F K B.A

private theorem gal_lift {g : BarPoints B.A.cover} {t : B.T}
    (h : Carries α p q (B.liftPoint g t)) (σ : GaloisSide F) :
    Carries α p q (B.liftPoint (σ • g) (σ • t)) := by
  change _ = barPoint (q * p⁻¹) at h ⊢
  have he : B.liftPoint (σ • g) (σ • t) = σ • B.liftPoint g t := by
    unfold liftPoint
    rw [bar_map_smul, bar_map_smul, smul_mul']
  rw [he, bar_map_smul, ← smul_inv', ← smul_mul', h, bar_fixed]

private theorem exists_first {g : BarPoints B.A.cover} {t : B.T}
    (h : Carries α p q (B.liftPoint g t)) :
    ∃ a : GaloisSide F → B.Tsc, ∀ σ, j (a σ) = (σ • g) * g⁻¹ := by
  choose a ha using fun σ : GaloisSide F =>
    (((transporter α p).2.2 B).2 q g t _ _ h (B.gal_lift h σ)).exists
  exact ⟨a, fun σ => (ha σ).1⟩

private theorem inv_iff : geometricConjugate α p q ↔ ∃ z, B.IsInv q z := by
  rw [StableRepresentatives.geometricConjugate_iff]
  constructor
  · rintro ⟨x, hx⟩
    have h := ((transporter α p).2.1 q x).mpr hx
    obtain ⟨g, t, e, -⟩ := ((transporter α p).2.2 B).1 (baseChangeCoeffEquiv F K G x)
    rw [e] at h
    obtain ⟨a, ha⟩ := B.exists_first h
    exact ⟨(a, B.toV t⁻¹), g, t, h, ha, rfl⟩
  · rintro ⟨_, g, t, h, -⟩
    refine ⟨(baseChangeCoeffEquiv F K G).symm (B.liftPoint g t),
      ((transporter α p).2.1 _ _).mp ?_⟩
    rwa [MulEquiv.apply_symm_apply]

private theorem second_change {t t' : B.T} {u : B.Tsc}
    (hf : B.act (t' * B.π u * t⁻¹) = t' * B.π u * t⁻¹) :
    B.toV t'⁻¹ = B.toV t⁻¹ * B.toV (B.π u) := by
  have he : B.toV (t' * B.π u * t⁻¹) = 1 := by
    apply Subtype.ext
    change (t' * B.π u * t⁻¹) / B.act _ = (1 : B.T)
    rw [hf, div_self']
  rw [map_mul, map_mul, map_inv] at he
  rw [map_inv, map_inv, inv_eq_iff_mul_eq_one]
  exact (by rw [mul_comm (B.toV t)⁻¹, ← mul_assoc]; exact he)

private theorem inv_change {z z'} (h : B.IsInv q z) (h' : B.IsInv q z') :
    ∃ u, z' = z * B.twisted.boundary u := by
  obtain ⟨g, t, hg, ha, hb⟩ := h
  obtain ⟨g', t', hg', ha', hb'⟩ := h'
  obtain ⟨u, ⟨hu, hf⟩, -⟩ := ((transporter α p).2.2 B).2 q _ _ _ _ hg hg'
  refine ⟨u, Prod.ext (funext fun σ => B.sc_injective ?_) ?_⟩
  · change j (z'.1 σ) = j (z.1 σ * (u⁻¹ * (σ • u)))
    rw [mul_comm u⁻¹, ← mul_assoc, mul_comm (z.1 σ), ha', map_mul, map_mul, ha,
      map_inv, bar_map_smul, hu, smul_mul', smul_inv']
    group
  · change z'.2 = z.2 * B.toV (B.π u)
    rw [hb', hb]
    exact B.second_change hf

private theorem inv_cycle [CharZero F] {z} (h : B.IsInv q z) : B.twisted.IsCycle z := by
  obtain ⟨g, t, hg, ha, hb⟩ := h
  refine ⟨?_, fun σ τ => ?_, fun σ => ?_⟩
  · have hG := B.A.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    have hc := Langlands.Endoscopy.LocalDuality.pointOrbit F K hG g
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
    exact ((IsLocallyConstant.iff_eventually_eq _).mp hc σ).mono fun τ ht =>
      B.sc_injective (by rw [ha, ha, show τ • g = σ • g from ht])
  · change z.1 (σ * τ) = z.1 σ * (σ • z.1 τ)
    rw [mul_comm]
    apply B.sc_injective
    rw [ha, map_mul, bar_map_smul, ha, ha, mul_smul, smul_mul', smul_inv']
    group
  · obtain ⟨u, ⟨hu, hf⟩, -⟩ := ((transporter α p).2.2 B).2 q _ _ _ _ hg (B.gal_lift hg σ)
    have he := B.second_change hf
    rw [← B.sc_injective ((ha σ).trans hu.symm), ← smul_inv'] at he
    have eq : B.actionV σ (B.toV t⁻¹) = B.toV (σ • t⁻¹) :=
      Subtype.ext (B.difference_smul σ t⁻¹).symm
    change B.toV (B.π (z.1 σ)) = z.2⁻¹ * B.actionV σ z.2
    rw [hb, eq, he, inv_mul_cancel_left]

private theorem ab_exists (h : rationalPoints G) : ∃ x, B.IsAb h⁻¹ x := by
  obtain ⟨g, t, he, -⟩ := ((transporter α p).2.2 B).1 (barPoint h)
  have hx := rational_carries α p h
  rw [he] at hx
  obtain ⟨a, ha⟩ := B.exists_first hx
  refine ⟨(a, t⁻¹), g⁻¹, ?_, fun σ => ?_⟩
  · rw [bar_inv, he, liftPoint, mul_inv_rev, map_inv, map_inv]
  · rw [smul_inv', inv_inv]
    exact ha σ

private theorem ab_project [CharZero F] {h : rationalPoints G} {x} (hx : B.IsAb h⁻¹ x) :
    B.abelian.IsCycle x ∧ B.IsInv ((rationalTwist α).conj h p) (B.project.push x) := by
  obtain ⟨g, hg, ha⟩ := hx
  have hz : B.IsInv ((rationalTwist α).conj h p) (B.project.push x) := by
    refine ⟨g⁻¹, x.2⁻¹, ?_, fun σ => ?_, ?_⟩
    · have hh := rational_carries α p h
      rw [← inv_inv (barPoint h), ← bar_inv, hg, mul_inv_rev, ← map_inv, ← map_inv] at hh
      exact hh
    · rw [smul_inv', inv_inv]
      exact ha σ
    · rw [inv_inv]; rfl
  have hc := B.inv_cycle hz
  refine ⟨⟨hc.1, hc.2.1, fun σ => ?_⟩, hz⟩
  change B.π (x.1 σ) = x.2⁻¹ * (σ • x.2)
  have he := bar_fixed σ h⁻¹
  rw [hg, smul_mul', ← bar_map_smul, ← bar_map_smul] at he
  apply SourceTorus.torus_injective B
  have hp : ι (B.π (x.1 σ)) = r (j (x.1 σ)) := scTorusPoints_square F K B.A _
  rw [hp, ha, mul_comm x.2⁻¹, map_mul, map_inv, map_mul, map_inv]
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]

end SourceTorus

theorem sourceInvariant : SourceInvariantStatement.{u} := by
  intro F _ _ G α p B
  exact ⟨fun _ => B.inv_iff, fun _ _ h => ⟨B.inv_cycle h, fun _ => B.inv_change h⟩,
    fun h => ⟨B.ab_exists h, fun _ => B.ab_project⟩⟩

end Langlands.Endoscopy.TwistedTransferFactor
