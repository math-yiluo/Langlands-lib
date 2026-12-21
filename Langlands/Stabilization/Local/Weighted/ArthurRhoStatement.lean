import Langlands.Stabilization.Local.Weighted.ArthurRho

/-! # Comparison with the leading Laurent coefficient -/

open Filter
open scoped Topology

universe u v w x

namespace Langlands.Stabilization.Local.Weighted

/-- Pole comparison for a family of rank-one orbit vectors after clearing the
Laurent denominator along a transverse cocharacter. -/
def ArthurRhoLaurent : Prop :=
  ∀ {K : Type u} [NontriviallyNormedField K] [CharZero K]
    {G : Type v} [Group G] {V : Type w} [NormedAddCommGroup V] [NormedSpace K V]
    {E : Type x} [AddCommGroup E] [Module ℝ E]
    (M N : Subgroup G) (ν : Kˣ →* G) (Λ : Representation K G V) (φ : V)
    (ω : E →ₗ[ℝ] ℝ) (βv : E) (u : M) (m : ℤ) (k : ℕ) (c : M → N → V),
    0 < ω βv → m ≠ 0 →
    let D := fun z : K => z ^ m - z ^ (-m)
    let f := fun (t : M) (v : N) =>
      ArthurRho.orbitVector N ν Λ φ (t.val * u.val * t.val⁻¹) v
    (∀ (t : M) (v : N), ∃ g : K → V, AnalyticAt K g 1 ∧ g 1 = c t v ∧
      ∀ᶠ z in 𝓝[≠] (1 : K), (D z) ^ k • f t v z = g z) →
    (∃ (t : M) (v : N), c t v ≠ 0) →
    (∀ (t : M) (v : N), MeromorphicAt (f t v) 1 ∧ ArthurRho.poleIndex (f t v) ≤ k ∧
      (c t v ≠ 0 → meromorphicOrderAt (f t v) 1 = ((-(k : ℤ)) : WithTop ℤ))) ∧
    IsGreatest (ArthurRho.poleIndices M N ν Λ φ u) k ∧
    rhoArt M N ν Λ φ ω βv u = (k : ℝ) / ω βv

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ArthurRhoLaurent
