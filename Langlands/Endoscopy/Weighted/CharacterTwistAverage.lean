import Langlands.Endoscopy.Weighted.FrobeniusTwistAverage

/-! # Character projections of Frobenius twist counts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TwistAverage
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {S : Type*} [AddCommGroup S] {B : Type*} [Group B]

/-- The pullback character of translations, with the minus sign in the Fourier coefficient. -/
def projectorCharacter {K : Type*} [Field K] (j : K ≃+* ℂ) (π : B →* Multiplicative S)
    (ψ : AddChar S ℂ) : B →* Kˣ :=
  (j.symm.toMonoidHom.comp ((AddChar.toMonoidHomEquiv (-ψ)).comp π)).toHomUnits

theorem projectorCharacter_apply {K : Type*} [Field K] (j : K ≃+* ℂ) (π : B →* Multiplicative S)
    (ψ : AddChar S ℂ) (b : B) : j (projectorCharacter j π ψ b : K) = ψ (-(π b).toAdd) :=
  j.apply_symm_apply _

variable [Fintype S] (f : S → ℂ)

theorem quotient_character [Fintype B] (π : B →* Multiplicative S) (hπ : Function.Surjective π)
    (ψ : AddChar S ℂ) :
    (∑ b, ψ (-(π b).toAdd) * f (π b).toAdd) / (Nat.card B : ℂ) = coefficient f ψ := by
  have h := quotient (fun l => ψ (-l) * f l) π hπ
  rw [trivial] at h
  exact h

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X) (j : PadicAlgCl ℓ ≃+* ℂ)
  (π : componentGroup k G →* Multiplicative S) (hπ : Function.Surjective π)
  (hfix : ∀ p, π (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp p)) =
    π (componentProjection k G p))
  (s : componentGroup k G → geometricPoints k G) (hs : Function.RightInverse s (componentProjection k G))

include hs hπ hfix in
theorem character (hc : FixedCounts f k G a π s) (ψ : AddChar S ℂ) :
    let χ := (projectorCharacter j π ψ).comp (componentProjection k G)
    ∃ F : CharacterOperators ℓ k G a χ, IsCharacterFrobenius ℓ k G a χ F ∧
      coefficient f ψ = j (characterTrace ℓ k G a χ F) := by
  let := geometricAction k G a
  let κ := projectorCharacter j π ψ
  have hκ : ∀ p, κ (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp p)) =
      κ (componentProjection k G p) := by
    intro p
    apply Units.ext
    apply j.injective
    rw [projectorCharacter_apply, projectorCharacter_apply, hfix]
  obtain ⟨_, h⟩ := schemeTrace ℓ k G X a
  obtain ⟨F, hF, ht⟩ := h κ hκ
  refine ⟨F, hF, ?_⟩
  obtain ⟨-, fB, _, hav⟩ := schemeAverage.{u,0} k G X a
  let := fB
  have e := (hav s hs (PadicAlgCl ℓ) κ hκ).symm.trans ht
  rw [← e, map_div₀, map_sum, map_natCast, ← quotient_character f π hπ ψ]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, map_natCast, projectorCharacter_apply, hc]

omit [Fact (ringChar k).Prime] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [QuasiCompact G.X.hom] in
theorem classMap_fixed (p : geometricPoints k G) :
    classMap k G (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp p)) =
      classMap k G (componentProjection k G p) := by
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let cl := Langlands.GroupTheory.twistClass σ
  change cl (σ p) = cl p
  have h : cl (p * (σ p)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff (N := (Langlands.GroupTheory.twistChange σ).range) _).mpr ⟨p, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h.symm

variable (idx : Classes k G ≃* Multiplicative S) (r : S → geometricPoints k G)
  (hr : ∀ l, (idx (Langlands.GroupTheory.twistClass
    (geometricFrobeniusOnPoints k G.toGrp) (r l))).toAdd = l)

include hr in
theorem character_of_representatives (h : letI := geometricAction k G a
    ∀ l, (Nat.card (FixedTwist (r l) (pointFrobenius k X)) : ℂ) = f l) (ψ : AddChar S ℂ) :
    let χ := (projectorCharacter j (idx.toMonoidHom.comp (classMap k G)) ψ).comp
      (componentProjection k G)
    ∃ F : CharacterOperators ℓ k G a χ, IsCharacterFrobenius ℓ k G a χ F ∧
      coefficient f ψ = j (characterTrace ℓ k G a χ F) := by
  obtain ⟨s, hs⟩ := (pointComponents k G).1.hasRightInverse
  exact character f ℓ k G a j (idx.toMonoidHom.comp (classMap k G))
    (idx.surjective.comp (classMap_surjective k G)) (fun p => congrArg idx (classMap_fixed k G p))
    s hs (counts_of_representatives k G f idx r hr a h s hs) ψ

end Langlands.Endoscopy.Weighted.TwistAverage
