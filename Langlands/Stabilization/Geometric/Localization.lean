import Langlands.Stabilization.Geometric.GeometricLocalization

/-! Detecting coefficients and stability by variation of the geometric tests. -/

noncomputable section

open Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

namespace DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

/-- Local finiteness of the nonzero members of a distribution family. -/
def FiniteOnSupports (d : D.Blocks) : Prop :=
  T.LocallyFinite {p | d p ≠ 0}

/-- One summand in a geometric expansion in a family of bases. -/
def summand (d : D.Blocks) {J : ζ.Part V → Type u}
    (B : ∀ p, Module.Basis (J p) ℂ (D.U p)) (f : T.space) (j : Σ p, J p) : ℂ :=
  (B j.1).repr (d j.1) j.2 * (B j.1 j.2).val f

end DistributionBasis

/-- Support, separation and stability criteria for geometric expansions. -/
def LocalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T),
    (∀ p (d : D.U p) (f : T.space), Disjoint (T.support f) (ζ.locus V p) → d.val f = 0) ∧
    (∀ (d : D.Blocks), D.FiniteOnSupports d → ∀ f : T.space,
      (Function.support fun p => (d p).val f).Finite ∧
      ∀ {J : ζ.Part V → Type u} (B : ∀ p, Module.Basis (J p) ℂ (D.U p)),
        (Function.support (D.summand d B f)).Finite ∧
        D.blockSum d f = ∑ᶠ j, D.summand d B f j) ∧
    (ζ.WeylConstant V →
      (∀ γ : D.Γ, D.admissibleΓ γ ↔ GeometricRange.elliptic.allowed γ.1) ∧
      (∀ δ : D.ΔE, D.admissibleΔE δ ↔ GeometricRange.elliptic.allowed δ.1) ∧
      ∀ k : GeometricRange, D.LocalVariation k →
        ∀ d : D.Blocks, D.FiniteOnSupports d →
          ((∀ f ∈ k.tests T, D.blockSum d f = 0) ↔ ∀ p, k.allowed p → d p = 0) ∧
          (D.StableSpan →
            ((∀ f ∈ k.tests T, f ∈ D.stablyNull → D.blockSum d f = 0) ↔
              ∀ p, k.allowed p → ∀ δ : D.delta p, (⟨p, δ⟩ : D.ΔE) ∉ D.Δ →
                (D.B p).repr (d p) δ = 0)))

end Langlands.Stabilization.Geometric
