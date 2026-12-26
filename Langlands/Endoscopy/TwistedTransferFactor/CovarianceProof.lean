import Langlands.Endoscopy.TwistedTransferFactor.Covariance
import Langlands.Endoscopy.TwistedTransferFactor.MatchingOrbitProof

/-! # Passing between relative quotients and covariance -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u

theorem covariance : CovarianceStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ _ _ α θ φ N E hG hα R n
  classical
  constructor
  · intro _ _ _ D S b hb
    constructor
    · intro h y z c x hc hx
      have e := h y.val.1 z.val.1 c hc x y.val.2
      rw [hx, NormData.extend, dite_eq_left z.property,
        NormData.extend, dite_eq_left y.property] at e
      rw [← hb z y, div_eq_iff_eq_mul]
      exact Units.ext e
    · intro h δ ε c hc x p
      have he := ((matchingOrbit N E).2 δ ε c hc).2.2 x p
      unfold NormData.extend
      by_cases hp : p ∈ N.locus E δ
      · have hq := he.mp hp
        rw [dite_eq_left hq, dite_eq_left hp]
        have a := h ⟨(δ, p), hp⟩ ⟨(ε, _), hq⟩ c x hc rfl
        rw [← hb, div_eq_iff_eq_mul] at a
        exact congrArg Units.val a
      · rw [dite_eq_right (mt he.mpr hp), dite_eq_right hp, mul_zero]
  · intro Δ hΔ
    have pointwise (δ ε : Regular φ) (p q : Regular α) (c : rationalPoints E.C.toGrp)
        (a : ℂˣ) (hc : geometricConjugate φ (E.includeCenter c * δ.val) ε.val)
        (k : geometricConjugate α p.val q.val) :
        Δ ε q = (a : ℂ) * Δ δ p ↔
          ∀ (hp : p.val ∈ N.locus E δ) (hq : q.val ∈ N.locus E ε),
            R.relative n ⟨(ε, q.val), hq⟩ ⟨(δ, p.val), hp⟩ = a := by
      have he := ((matchingOrbit N E).2 δ ε c hc).2.1 p q k
      by_cases hp : p.val ∈ N.locus E δ
      · have hq := he.mp hp
        let y : N.Pairs E := ⟨(δ, p.val), hp⟩
        let z : N.Pairs E := ⟨(ε, q.val), hq⟩
        have iv : discriminant N E hG hα y = discriminant N E hG hα z :=
          Units.ext (discriminantInvariance.2 F G H J α E δ ε c p q hc k)
        have ratio := hΔ.2 z y
        rw [RelativeTerms.rawRelative, iv, div_self', mul_one] at ratio
        change Δ ε q / Δ δ p = (R.relative n z y : ℂ) at ratio
        rw [← div_eq_iff ((hΔ.1 δ p).mpr hp), ratio]
        exact ⟨fun e _ _ => Units.ext e, fun e => congrArg Units.val (e hp hq)⟩
      · have zero {d : Regular φ} {r : Regular α} (hr : r.val ∉ N.locus E d) : Δ d r = 0 :=
          not_ne_iff.mp (mt (hΔ.1 d r).mp hr)
        rw [zero (r := p) hp, zero (r := q) (mt he.mpr hp), mul_zero]
        exact ⟨fun _ h => (hp h).elim, fun _ => rfl⟩
    refine ⟨pointwise, fun m => ⟨?_, ?_⟩⟩
    · intro h y z c x hc hx
      have k : geometricConjugate α y.val.2 z.val.2 := hx ▸ rational_geometric α x y.val.2
      exact (pointwise _ _ (sourcePoint N E y) (sourcePoint N E z) c (m c x) hc k).mp
        (h _ _ c hc _ _ x hx) y.property z.property
    · intro h δ ε c hc p q x hx
      have k : geometricConjugate α p.val q.val := hx ▸ rational_geometric α x p.val
      exact (pointwise δ ε p q c (m c x) hc k).mpr fun hp hq =>
        h ⟨(δ, p.val), hp⟩ ⟨(ε, q.val), hq⟩ c x hc hx

end Langlands.Endoscopy.TwistedTransferFactor
