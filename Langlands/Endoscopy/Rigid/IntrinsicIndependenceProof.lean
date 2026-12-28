import Langlands.Endoscopy.Rigid.IntrinsicTransport
import Langlands.Endoscopy.Rigid.IntrinsicRefinement
import Langlands.Endoscopy.Rigid.IntrinsicCocycle
import Langlands.Endoscopy.Rigid.SL2ConjugationReduction

/-! # Intrinsic independence of the normalized rigid factor (5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

namespace Intrinsic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The point identification of the torus in a factor witness realizes the full centralizer. -/
theorem centralizerG {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    {p : affinePoints G (CommAlgCat.of F F)} {δ : RationalPoint K G}
    (hp : δ.val = GaloisPoint.extend F K G p)
    {κ : affinePoints T.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δ.val)}
    (hκ : Function.Bijective κ)
    (hi : ∀ x, (κ x).val = affinePointsTarget _ i (CommAlgCat.of F K) x) :
    CentralizerLeImage F K i p := by
  intro x hx
  rw [← hp] at hx
  have hm : x ∈ pointCentralizer δ.val := by
    rw [pointCentralizer, Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = _)
    exact hx.symm
  obtain ⟨a, ha⟩ := hκ.2 ⟨x, hm⟩
  exact ⟨a, (hi a).symm.trans (congrArg Subtype.val ha)⟩

end Intrinsic

open Intrinsic

set_option maxHeartbeats 2500000 in
/-- Kaletha's rigid transfer factor (5.1) is independent of the witnesses on a strongly
regular matching pair (Proposition 5.6, independence assertion). -/
theorem rigidFactorIntrinsicIndependence : RigidFactorIntrinsicIndependenceStatement.{u} := by
  intro F K _ _ _ _ _ _ inv _ W _ iotaT hi hsurj WF _ _ L D q XG _ _ hG dG jG xG
    XH _ _ _ hH dH jH xH ℓ ζ s s₀ sH hd Δ hΔ t γH δ' v₁ v₂ hm hv₁ hv₂
  obtain ⟨a₁, b₁, h₁, rfl⟩ := hv₁
  obtain ⟨a₂, b₂, h₂, rfl⟩ := hv₂
  obtain ⟨δ₁, p₁, d₁, X₁, hX₁, e₁, i₁, U₁, j₁, f₁, u₁, κ₁, hσ₁, hZ₁, c₁, r₁, s₁,
    hp₁, hd₁, hi₁, hj₁, hf₁, ha₁, he₁, hu₁, hδ₁, hκ₁, hk₁, hc₁, hr₁, hs₁, rfl, rfl⟩ := h₁
  obtain ⟨δ₂, p₂, d₂, X₂, hX₂, e₂, i₂, U₂, j₂, f₂, u₂, κ₂, hσ₂, hZ₂, c₂, r₂, s₂,
    hp₂, hd₂, hi₂, hj₂, hf₂, ha₂, he₂, hu₂, hδ₂, hκ₂, hk₂, hc₂, hr₂, hs₂, rfl, rfl⟩ := h₂
  -- The intervening ordinary stable conjugacy carries the second element to the first.
  obtain ⟨d₀, hd₀, hg₀⟩ := between d₁ d₂ (hd₁.trans hd₂.symm)
  have hx : d₀.conj⁻¹ * GaloisPoint.extend F K XG.G δ₁ * (d₀.conj⁻¹)⁻¹ =
      GaloisPoint.extend F K XG.G δ₂ := by
    have hx₀ : d₀.conj * p₂.val * d₀.conj⁻¹ = p₁.val := d₀.conj_eq.trans hd₀
    change d₀.conj⁻¹ * _ * _ = _
    unfold GaloisPoint.extend
    rw [← hp₁, ← hp₂, ← hx₀]
    group
  -- Identify the admissible isomorphisms and descend the comparison to the quotients.
  have := hG.reductive.smooth
  have := hH.reductive.smooth
  have hcent := centralizerH hm hj₁ hu₁
  obtain ⟨φ, ψ, hcomm, hψ, hφ⟩ := Intrinsic.compare (rootsAgree hd) hi₁ hi₂ hj₁ hj₂ ha₁ ha₂
    hcent hu₁ hu₂ hδ₁ hδ₂ (centralizerG hp₁ hκ₁ hk₁) (centralizerG hp₂ hκ₂ hk₂) _ hx
  have hg := bandSquare hG.central hX₁ e₁ e₂ hi₂ he₁ he₂ φ.hom d₀.conj⁻¹ hφ
  obtain ⟨b, hb⟩ := descendIso hX₁ hX₂ φ (e₁ ≪≫ e₂.symm) hg
  have hr := barSquare hX₁ hr₁ hr₂ hcomm hψ hb
  have hpair := pairing_eq hi hX₁ hX₂ hs₁ hs₂ φ.hom b _ hg hb hr c₁
  -- The difference class is the invariant for the trivial twist.
  obtain ⟨c₀, hc₀, hprod⟩ := changeClass hG.central hsurj d₁ d₂ d₀ hg₀ he₁ he₂ hκ₁ hκ₂
    hk₁ hk₂ hc₁ hc₂ hg hφ
  have hstable : Δ γH δ₂ * (((torusPairing iotaT X₂ hX₂ c₀ s₂)⁻¹ : ℂˣ) : ℂ) = Δ γH δ₁ := by
    apply hΔ
    exact ⟨_, _, ⟨δ₂, p₂, d₀, X₂, hX₂, e₂, i₂, U₂, j₂, f₂, u₂, κ₂, hσ₂, hZ₂, c₀, r₂, s₂,
      hp₂, hd₀.trans hp₁, hi₂, hj₂, hf₂, ha₂, he₂, hu₂, hδ₂, hκ₂, hk₂, hc₀, hr₂, hs₂,
      rfl, rfl⟩, rfl⟩
  rw [hprod, torusPairing_mul hi.additive, hpair, mul_inv_rev, Units.val_mul, ← mul_assoc, hstable]

end Langlands.Endoscopy.Rigid
