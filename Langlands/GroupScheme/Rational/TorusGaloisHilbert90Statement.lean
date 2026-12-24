import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.Maximal

/-! # Hilbert's Theorem 90 for tori over small open subgroups of the Galois group -/

noncomputable section

namespace Langlands.GroupScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Hilbert's Theorem 90 for a torus over a splitting field (Serre, *Galois cohomology*, III.4.3,
step (ii) of the proof of Theorem 4). Let `F` be a field with separable closure `K` and `T` a
torus over `F`. There is an open subgroup `Δ₀` of `Gal(K/F)` such that for every open subgroup
`Δ ≤ Δ₀`, every locally constant `a : Gal(K/F) → T(K)` satisfying the cocycle identity
`a(δε) = a(δ) δ(a(ε))` on `Δ` is a coboundary on `Δ`: `a(δ) = t⁻¹ δ(t)` for some `t ∈ T(K)`
and all `δ ∈ Δ`. In the source, `Δ₀` fixes a finite splitting field of `T`. -/
def TorusGaloisHilbert90Statement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : GroupScheme (Spec (CommRingCat.of F))), IsTorus T →
    ∃ Δ₀ : Subgroup (K ≃ₐ[F] K), IsOpen (Δ₀ : Set (K ≃ₐ[F] K)) ∧
      ∀ Δ : Subgroup (K ≃ₐ[F] K), IsOpen (Δ : Set (K ≃ₐ[F] K)) → Δ ≤ Δ₀ →
      ∀ a : (K ≃ₐ[F] K) → T.affinePoints (CommAlgCat.of F K), IsLocallyConstant a →
        (∀ δ ∈ Δ, ∀ ε ∈ Δ, a (δ * ε) = a δ * δ • a ε) →
        ∃ t, ∀ δ ∈ Δ, a δ = t⁻¹ * δ • t

end Langlands.GroupScheme
