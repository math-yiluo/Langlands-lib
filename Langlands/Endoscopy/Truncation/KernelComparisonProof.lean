import Langlands.Endoscopy.Truncation.KernelComparison
import Langlands.Endoscopy.Truncation.EquivarianceProof
import Langlands.Endoscopy.Truncation.SplitCentreProof
import Langlands.Endoscopy.Truncation.KernelFinitenessProof

/-! # Comparison of the first-variable truncated twisted kernel: proof

`kernelComparison` proves `KernelComparisonStatement` from `equivariance`, `splitCentre` and
`kernelFiniteness`. The twisted column is the weighted pullback of the ordinary column, which is
the rational pullback `RationalPullback.action` evaluated by `action_apply`; equivariance of
truncation then gives the pointwise comparison. Truncation preserves the first central character,
the second one comes out of the truncation as a constant, and the two cancel on the diagonal,
which therefore descends to the canonical quotient.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces RationalPullback

/-- **Comparison of the first-variable truncated twisted kernel** for a geometrically compatible
automorphism and a preserved split-centre character. -/
theorem kernelComparison : KernelComparisonStatement := by
  intro F _ _ G _ _ _ T i _ ν K hG hi hν D hK hρ e σ w hc
  obtain ⟨hbs, heq⟩ := (equivariance hG hi hν D hK hρ).1 e σ w hc
  obtain ⟨hbZ, hdesc, -, hcentre⟩ := splitCentre hG hi hν D hK hρ e
  generalize adelicPointsIso F e = b at hbs heq hbZ hcentre ⊢
  have hbΓ : ∀ x, b x ∈ rationalSubgroup F G ↔ x ∈ rationalSubgroup F G := fun x => by
    rw [← hbs (b x), ContinuousMulEquiv.symm_apply_apply]
  intro ω χ hωc hχc hω hrad hcarry
  refine ⟨fun hint => ?_, fun f hf => ?_⟩
  · -- The central datum: `θ = b⁻¹` preserves `Γ` and `Z`, and the compatibility of the two
    -- characters is `CarriesCharacter` at `z' = z`, `z = b⁻¹ z'`.
    have hstable : ∀ g, b.symm g ∈ RestrictionSplitCentre.canonicalSubgroup F G ↔
        g ∈ RestrictionSplitCentre.canonicalSubgroup F G := fun g => by
      rw [← hbZ (b.symm g), ContinuousMulEquiv.apply_symm_apply]
    refine ⟨{ central := RestrictionSplitCentre.canonicalSubgroup_le_center F G
              θ := b.symm
              rational := hbs
              stable := hstable
              ω := ω
              trivial := hω
              χ := χ
              intersection := hint
              compatible := fun z => ?_ }, rfl, rfl, rfl⟩
    rw [hcarry _ z (by simp), mul_comm]
  · obtain ⟨hfin, -, hcol, hrow, htw⟩ := kernelFiniteness hG χ f hf
    obtain ⟨hfin', htw'⟩ := htw b hbΓ
    refine ⟨hfin, hfin', fun a p => ?_⟩
    -- The twisted column is the weighted pullback of the ordinary column.
    have htc : ∀ y, twistedColumn b ω a f y = weighted b.toMulEquiv ω a (column f y) := by
      intro y
      funext x
      rw [twistedColumn, htw']
      rfl
    -- Its truncation is a section with the first central character `χ`.
    have hsec : ∀ y, IsSection χ
        (truncation hG hi D hK hρ p (twistedColumn b ω a f y)) := by
      intro y
      rw [htc y]
      exact ((hcentre ω hω hωc χ hχc).2 χ hcarry a (column f y) (hcol y).2 p).2.1
    -- Equivariance applied to the column as a rationally invariant function.
    have hpt : ∀ y x : AdelicGroupPoints F G,
        let ψ := fun t => column f y (t * b a)
        ConvergesAt hG hi D hK hρ p (twistedColumn b ω a f y) x ∧
        ConvergesAt hG hi D hK hρ (w p) ψ (b x) ∧
        truncation hG hi D hK hρ p (twistedColumn b ω a f y) x =
          (ω (b (x * a)) : ℂ) * truncation hG hi D hK hρ (w p) ψ (b x) ∧
        (a ∈ K → ConvergesAt hG hi D hK hρ (w p) (column f y) (b (x * a)) ∧
          truncation hG hi D hK hρ p (twistedColumn b ω a f y) x =
            weighted b.toMulEquiv ω a (truncation hG hi D hK hρ (w p) (column f y)) x) := by
      intro y x
      obtain ⟨hinv, -⟩ := isSection_iff.mp (hcol y).2
      let φ : Functions (rationalSubgroup F G) :=
        ⟨column f y, fun r t => hinv r.val r.property t⟩
      have hU : (action (rationalSubgroup F G) b.toMulEquiv.symm hbs ω hω 1 a φ).val =
          twistedColumn b ω a f y := by
        funext g
        refine (action_apply _ _ hbs ω hω 1 a φ g).trans ?_
        rw [htc y]
        rfl
      have h := heq ω hω hωc hrad 1 a φ (hcol y).1 p x
      dsimp only at h
      rw [hU] at h
      exact ⟨h.1, h.2.1, h.2.2.1, fun ha => ⟨(h.2.2.2 ha).1, (h.2.2.2 ha).2.1⟩⟩
    refine ⟨fun y => ⟨hsec y, hpt y⟩, ?_⟩
    -- The diagonal of the comparison.
    have hcomp : ∀ x, truncatedDiagonal hG hi D hK hρ b ω a f p x =
        (ω (b (x * a)) : ℂ) *
          truncation hG hi D hK hρ (w p) (fun t => column f x (t * b a)) (b x) :=
      fun x => (hpt x x).2.2.1
    -- The diagonal is a section with trivial character.
    have hone : IsSection 1 (truncatedDiagonal hG hi D hK hρ b ω a f p) := by
      refine isSection_iff.mpr ⟨fun r hr x => ?_, fun z x => ?_⟩
      · have hcr : twistedColumn b ω a f (r * x) = twistedColumn b ω a f x := by
          rw [htc, htc]
          congr 1
          funext t
          exact (isSection_iff.mp (hrow t)).1 r hr x
        change truncation hG hi D hK hρ p (twistedColumn b ω a f (r * x)) (r * x) =
          truncation hG hi D hK hρ p (twistedColumn b ω a f x) x
        rw [hcr]
        exact (isSection_iff.mp (hsec x)).1 r hr x
      · have hcz : twistedColumn b ω a f (z.val * x) =
            fun t => (((χ⁻¹ : _ →* Circle) z : Circle) : ℂ) * twistedColumn b ω a f x t := by
          rw [htc, htc]
          funext t
          change (ω (b (t * a)) : ℂ) * column f (z.val * x) (b (t * a)) =
            _ * ((ω (b (t * a)) : ℂ) * column f x (b (t * a)))
          rw [(isSection_iff.mp (hrow (b (t * a)))).2 z x]
          ring
        change truncation hG hi D hK hρ p (twistedColumn b ω a f (z.val * x)) (z.val * x) =
          _ * truncation hG hi D hK hρ p (twistedColumn b ω a f x) x
        rw [hcz, truncation_const_mul, (isSection_iff.mp (hsec x)).2 z x, ← mul_assoc,
          ← Circle.coe_mul, MonoidHom.inv_apply, inv_mul_cancel, MonoidHom.one_apply]
    -- Descent gives the unique scalar function on the canonical quotient.
    obtain ⟨k, hk, huniq⟩ := (hdesc _).mp hone
    exact ⟨k, fun x => ⟨hk x, (hk x).trans (hcomp x)⟩, fun k' hk' => huniq k' fun x => (hk' x).1⟩

end Langlands.Endoscopy.Truncation
