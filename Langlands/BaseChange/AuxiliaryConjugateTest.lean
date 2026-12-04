import Langlands.BaseChange.AuxiliaryGaloisTest
import Langlands.Representation.Smooth.SmoothPart.BasicProof

/-!
# Conjugating a test

Restriction of scalars along two `F`-bases of `E` differs by an inner automorphism of
`GL_{md}(F)`, so the auxiliary test of Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1 (printed pp. 185–186), built for an integral basis is transported to an arbitrary
basis by conjugation. This module shows that conjugation preserves supercuspidal coefficient
combinations, and gives a criterion for the compactness of the support modulo a central
subgroup.
-/

noncomputable section

open Function

namespace Langlands.BaseChange.ResidueRigidity

universe u

section Coefficient

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

/-- A conjugate `g ↦ f(Q⁻¹ g Q)` of a supercuspidal coefficient is a supercuspidal
coefficient. -/
theorem IsSupercuspidalCoefficient.conj {f : GeneralLinear N K → ℂ}
    (hf : IsSupercuspidalCoefficient f) (Q : GeneralLinear N K) :
    IsSupercuspidalCoefficient (fun g => f (Q⁻¹ * g * Q)) := by
  obtain ⟨V, _, _, ρ, hsm, hirr, hsc, ℓ, w, hℓ, rfl⟩ := hf
  refine ⟨V, _, _, ρ, hsm, hirr, hsc, ρ.dual Q ℓ, ρ Q w,
    Langlands.isSmoothVector_apply (ρ := ρ.dual) Q hℓ, ?_⟩
  funext g
  change ℓ (ρ (Q⁻¹ * g * Q) w) = ℓ (ρ Q⁻¹ (ρ g (ρ Q w)))
  rw [map_mul, map_mul]
  rfl

/-- Conjugation preserves the span of the supercuspidal coefficients. -/
theorem conj_mem_span {f : GeneralLinear N K → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f}) (Q : GeneralLinear N K) :
    (fun g => f (Q⁻¹ * g * Q)) ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f} := by
  have hle : Submodule.span ℂ {f : GeneralLinear N K → ℂ | IsSupercuspidalCoefficient f} ≤
      (Submodule.span ℂ {f | IsSupercuspidalCoefficient f}).comap
        (LinearMap.funLeft ℂ ℂ (fun g : GeneralLinear N K => Q⁻¹ * g * Q)) :=
    Submodule.span_le.2 fun f hf => Submodule.subset_span (hf.conj Q)
  exact hle hf

end Coefficient

section Support

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A]

/-- **Compactness of the projected support.** Let `z : A → G` have central image and let `f`
be locally constant with `f(z(a) g) = χ(a) f(g)` for nonzero `χ(a)`. If the image of the support
of `f` in `G ⧸ z(A)` lies in a compact set, it is compact. -/
theorem isCompact_quotientSupport_of_subset (z : A →* G) (hcen : ∀ a g, z a * g = g * z a)
    {f : G → ℂ} (hloc : IsLocallyConstant f) (χ : A → ℂ) (hχ : ∀ a, χ a ≠ 0)
    (hequiv : ∀ a g, f (z a * g) = χ a * f g) {K : Set (G ⧸ z.range)} (hK : IsCompact K)
    (hsub : ∀ g, f g ≠ 0 → (QuotientGroup.mk g : G ⧸ z.range) ∈ K) :
    IsCompact (Hecke.CentralCharacterTest.quotientSupport z.range f) := by
  have hsat : QuotientGroup.mk ⁻¹' Hecke.CentralCharacterTest.quotientSupport z.range f =
      support f := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [QuotientGroup.eq] at hyx
      obtain ⟨c, hc⟩ := hyx
      have hx : x = z c * y := by
        rw [hcen, hc]
        group
      rw [mem_support, hx, hequiv]
      exact mul_ne_zero (hχ c) hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hclosed : IsClosed (Hecke.CentralCharacterTest.quotientSupport z.range f) := by
    have hs : IsClopen (support f) := (hloc.isClopen_fiber 0).compl
    exact (QuotientGroup.isQuotientMap_mk z.range).isCoinducing.isClosed_preimage.mp
      (hsat ▸ hs.isClosed)
  refine hK.of_isClosed_subset hclosed ?_
  rintro _ ⟨g, hg, rfl⟩
  exact hsub g hg

end Support

end Langlands.BaseChange.ResidueRigidity
