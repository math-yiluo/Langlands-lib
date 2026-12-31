import Langlands.Stabilization.Local.Weighted.ModifiedRho

/-! # The rank-one pole calculation under a central covering -/

noncomputable section
open Filter Topology
namespace Langlands.Stabilization.Local.Weighted

universe k g s e d v

namespace ArthurRho

/-- Regularity of the transverse germ for Arthur's conjugation equation. -/
def RegularEquation {K : Type k} [NontriviallyNormedField K] {G : Type g} [Group G]
    (M N : Subgroup G) (ν : Kˣ →* G) (u : M) : Prop :=
  ∀ (t : M) (v : N), ∀ᶠ z in 𝓝[≠] (1 : K), ∃ hz : z ≠ 0,
    let a := ν (Units.mk0 z hz)
    let y := t.val * u.val * t.val⁻¹
    ∃! n : N, a * (y * v.val) = n.val⁻¹ * (a * y) * n.val

/-- Comparison of the two geometric rank-one tests before computing any poles. -/
structure PoleCover {K : Type k} [NontriviallyNormedField K] {S : Type s} [Group S]
    {G : Type g} [Group G] {A : Type d} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {E : Type e} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace K V]
    (P Q : Subgroup S) (M N : Subgroup G) (X : RankOneTest K S A V)
    (Y : RankOneTest K G E V) (j : A →ₗ[ℝ] E) (u : P) (w : M) (q : S →* G) : Prop where
  levi : P.map q ≤ M
  central : ∀ m : M, ∃ z : Subgroup.center G, ∃ t : P, m.val = z.val * q t.val
  radical : Q.map q = N
  element : q u.val = w.val
  torus : ∀ z, q (X.cocharacter z) = Y.cocharacter z
  vector : X.vector = Y.vector
  pullback : ∀ x, X.representation x = Y.representation (q x)
  coroot : j X.coroot = Y.coroot
  weight : ∀ a, X.weight a = Y.weight (j a)
  starRegular : RegularEquation P Q X.cocharacter u
  regular : RegularEquation M N Y.cocharacter w

end ArthurRho
open ArthurRho

/-- The primitive coefficient comparison in the proof of MW III.3.2(1). -/
def CoverPoleLaws : Prop :=
  ∀ {K : Type k} [NontriviallyNormedField K] {S : Type s} [Group S]
    {G : Type g} [Group G] {A : Type d} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {E : Type e} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace K V]
    (P Q : Subgroup S) (M N : Subgroup G) (X : RankOneTest K S A V)
    (Y : RankOneTest K G E V) (j : A →ₗ[ℝ] E) (u : P) (w : M) (q : S →* G),
    PoleCover P Q M N X Y j u w q →
    (∀ (t : P) (v : Q) (m : M) (n : N),
      q (t.val * u.val * t.val⁻¹) = m.val * w.val * m.val⁻¹ → q v.val = n.val →
      orbitVector Q X.cocharacter X.representation X.vector (t.val * u.val * t.val⁻¹) v
        =ᶠ[𝓝[≠] (1 : K)]
      orbitVector N Y.cocharacter Y.representation Y.vector (m.val * w.val * m.val⁻¹) n) ∧
    poleIndices P Q X.cocharacter X.representation X.vector u =
      poleIndices M N Y.cocharacter Y.representation Y.vector w ∧
    rhoArt P Q X.cocharacter X.representation X.vector X.weight X.coroot u =
      rhoArt M N Y.cocharacter Y.representation Y.vector Y.weight Y.coroot w

#check Langlands.Stabilization.Local.Weighted.ArthurRho.PoleCover
#check Langlands.Stabilization.Local.Weighted.CoverPoleLaws

end Langlands.Stabilization.Local.Weighted
