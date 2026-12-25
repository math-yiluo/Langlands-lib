import Langlands.Endoscopy.Archimedean.EllipticParameter
import Langlands.Endoscopy.Archimedean.LiftTwistProof
import Langlands.Endoscopy.Archimedean.LiftConjugacyProof
import Mathlib.Analysis.Complex.RealDeriv

/-! # Recovering twists and phases from conjugacy -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d
variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ : ParabolicPair R}
  {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {n : ℕ} {H : Height B n}

namespace Height

private theorem exp_deriv (c : ℂ) :
    HasDerivAt (fun r : ℝ => Complex.exp (c * r)) c 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul c).cexp

theorem SplitCoordinates.character_inj (hh : H.SplitCoordinates R) {z t : PW.Parameter n}
    (he : ∀ a ∈ fixedSplit R B, exponential z (H.group a) = exponential t (H.group a)) :
    z = t := by
  ext i
  have hfun : (fun r : ℝ => Complex.exp (z i * r)) =
      (fun r : ℝ => Complex.exp (t i * r)) := by
    funext r
    let y : PW.Parameter n := WithLp.toLp 2 fun j => if j = i then (r : ℂ) else 0
    have hy : PW.realPart y = y := by
      ext j
      by_cases h : j = i <;> simp [PW.realPart, y, h]
    obtain ⟨a, ha, hay⟩ := hh.surjOn (show y ∈ {x | PW.realPart x = x} from hy)
    have e := he a ha
    rw [hay] at e
    simpa [exponential, y] using e
  have hd := exp_deriv (z i)
  rw [hfun] at hd
  exact hd.unique (exp_deriv (t i))

end Height

namespace NormalizerLift

variable {p q : NormalizerLift.{u,v,w} B ω}

theorem IsElliptic.nontrivial (hp : p.IsElliptic P₀) : Nontrivial p.rep.Space := by
  obtain ⟨_, _, P, h, ν, _, _, _, hd, _⟩ := hp
  exact hd.1.1

theorem TrivialOnSplit.twist_eq (hp : p.TrivialOnSplit R) (hq : q.TrivialOnSplit R)
    (hn : Nontrivial p.rep.Space) (hh : H.SplitCoordinates R) {z t : PW.imaginary n}
    (h : (p.twist H z).Conjugate (q.twist H t)) : z = t := by
  obtain ⟨g, e, U, _, he, hU, _⟩ := h
  change p.levi ≃* q.levi at e
  change p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space at U
  apply Subtype.ext
  apply hh.character_inj
  intro a ha
  let m : p.levi := ⟨a, hp.1 ha⟩
  have hm : (e m : G) = a :=
    mul_right_cancel ((he m).trans ((Subgroup.mem_center_iff.mp ha.2.1) g))
  have hq' : (e m : G) ∈ fixedSplit R B := hm.symm ▸ ha
  obtain ⟨x, hx⟩ := exists_ne (0 : p.rep.Space)
  have eq := hU m x
  change U (Height.exponential z (H.group a) • p.rep.action m x) =
    Height.exponential t (H.group (e m)) • q.rep.action (e m) (U x) at eq
  rw [hp.2 m ha, hq.2 (e m) hq', hm, map_smul] at eq
  exact smul_left_injective ℂ (U.map_ne_zero_iff.mpr hx) eq

theorem TrivialOnSplit.twist_conjugate_iff (hp : p.TrivialOnSplit R)
    (hq : q.TrivialOnSplit R) (hn : Nontrivial p.rep.Space) (hh : H.SplitCoordinates R)
    (z t : PW.imaginary n) :
    (p.twist H z).Conjugate (q.twist H t) ↔ z = t ∧ p.Conjugate q := by
  have same := p.modify_conjugate_iff q (H.twist ω z) (H.twist_norm ω z)
  constructor
  · intro h
    have e := hp.twist_eq hq hn hh h
    subst t
    exact ⟨rfl, same.mp h⟩
  · rintro ⟨rfl, h⟩
    exact same.mpr h

end NormalizerLift

theorem ellipticTwistSeparation : EllipticTwistSeparationStatement.{u,v,w,d} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B ω n H hh p q hp hq a b z t
  have ha : (p.phase a).TrivialOnSplit R := hp.2
  have hb : (q.phase b).TrivialOnSplit R := hq.2
  have hc : (p.phase b).TrivialOnSplit R := hp.2
  refine ⟨ha.twist_conjugate_iff hb hp.1.nontrivial hh z t, ?_⟩
  rw [ha.twist_conjugate_iff hc hp.1.nontrivial hh]
  refine and_congr_right fun _ => ⟨fun h => hp.1.2.1.eq_phase a b h (.refl p), ?_⟩
  rintro rfl
  exact .refl _

end Langlands.Endoscopy.Archimedean
