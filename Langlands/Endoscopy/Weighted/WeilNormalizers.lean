import Langlands.Endoscopy.Weighted.PinnedNormalizers
import Langlands.Endoscopy.Weighted.AbsoluteTorusFactor

/-! # Changing the common conjugator in the two Weil lifts -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeilTorus
open Principal

variable {W U V L M : Type*} [Group W] [CommGroup U] [CommGroup V] [Group L] [Group M]
  [MulDistribMulAction W L] [MulDistribMulAction W M]
  {Y : TorusComplex W U V} {ρ : L →* M} (A : WeilTorus Y ρ)

/-- The two lifts split into their torus terms and normalizers, with the
endoscopic normalizer and the point in coordinates before conjugation. -/
structure Words where
  left : W → U
  right : W → U
  n : W → L
  m : W → L
  g : L
  s₀ : M
  ambient : ∀ w, A.p w = A.sc (left w) * n w
  endoscopic : ∀ w, A.q w = A.sc (right w) * (g * m w * (w • g)⁻¹)
  point : A.ad A.s = ρ g * s₀ * (A.θ (ρ g))⁻¹

namespace Words
variable {A} (r : A.Words)

def remainder (w : W) := A.t w / (r.left w / r.right w)

theorem sc_remainder (w : W) :
    A.sc (r.remainder w) = normalizerRatio w (r.n w) (r.m w) r.g := by
  have ht : r.remainder w = (r.left w)⁻¹ * A.t w * r.right w := by
    rw [remainder,div_eq_mul_inv,inv_div,div_eq_mul_inv]
    ac_rfl
  rw [ht,map_mul,map_mul,map_inv,A.coord,r.ambient,r.endoscopic,normalizerRatio]
  group

theorem action (w : W) (t : U) :
    A.sc (Y.act₀ w t) = r.n w * w • A.sc t * (r.n w)⁻¹ := by
  have he : A.sc (Y.act₀ w t) = (A.sc (r.left w))⁻¹ * A.sc (Y.act₀ w t) * A.sc (r.left w) := by
    rw [← map_inv, ← map_mul, ← map_mul, mul_comm _ (r.left w), mul_inv_cancel_left]
  rw [he, A.action, r.ambient]
  group

/-- Remove the change in the conjugator, leaving its ordinary torus boundary. -/
theorem change (w : W) (g₀ : L) (t x : U) (hg : r.g = A.sc t * g₀)
    (hx : A.sc x = normalizerRatio w (r.n w) (r.m w) g₀) :
    r.remainder w = x * (t⁻¹ * Y.act₀ w t) := by
  apply A.sc_injective
  rw [r.sc_remainder,hg]
  exact normalizerRatio_boundary _ _ _ _ _ _ _ _ hx.symm (r.action w t)

theorem point_change (g₀ : L) (t : U) (v : V) (hg : r.g = A.sc t * g₀)
    (hv : A.ad v = ρ g₀ * r.s₀ * (A.θ (ρ g₀))⁻¹)
    (hc : A.ad v * ρ (A.sc t) = ρ (A.sc t) * A.ad v) :
    A.s = v * Y.d t := by
  apply A.ad_injective
  rw [r.point, hg, map_mul, map_mul, mul_inv_rev, map_mul, A.differential,
    ← mul_assoc (A.ad v), hc, hv]
  group

/-- Combine the two changes of representative after removing the supported
character product and inserting the external correction. -/
theorem corrected (w : W) (g₀ : L) (t x u χ s d v : U) (hg : r.g = A.sc t * g₀)
    (hx : A.sc (x / u) = normalizerRatio w (r.n w) (r.m w) g₀)
    (he : r.left w / r.right w = s * χ) (hu : s * d = u * (v⁻¹ * Y.act₀ w v)) :
    A.t w / χ * d = x * ((t * v)⁻¹ * Y.act₀ w (t * v)) := by
  have hr := r.change w g₀ t (x / u) hg hx
  rw [remainder, he, div_eq_iff_eq_mul] at hr
  calc
    _ = (x / u * (t⁻¹ * Y.act₀ w t)) * (s * d) := by
      rw [hr, ← mul_assoc, mul_div_cancel_right]
      exact mul_assoc _ _ _
    _ = _ := by
      rw [hu, ← mul_assoc, mul_right_comm _ _ u, div_mul_cancel, mul_inv, map_mul]
      ac_rfl

end Words
end Langlands.Endoscopy.Weighted.WeilTorus
