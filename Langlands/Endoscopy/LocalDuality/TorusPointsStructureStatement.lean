import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.Maximal
import Mathlib.GroupTheory.Nilpotent

/-! # Maximal tori of `G_K` on `K`-points: normalizer, Cartan subgroup and conjugacy -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The structure of maximal tori of an affine algebraic group on `K`-points, as used in the
proof of Borel–Serre (Serre, *Galois cohomology*, III.4.3, proof of Theorem 4). Let `F` be a
field of characteristic `0` with separable closure `K` and `G` an affine algebraic group over
`F`. There is a normal subgroup `G0` of `G(K)` (in the source, the `K`-points of the identity
component), stable under `Gal(K/F)`, such that for every maximal torus `j : S → G_K` with group
of `K`-points `T ⊆ G(K)`:

* `T` is a commutative subgroup of `G0`;
* every maximal torus of `G_K` has `K`-points `g⁻¹ T g` for some `g ∈ G0` (conjugacy);
* there is a subgroup `U` of `G0` commuting with `T` such that every element of `G0` centralizing
  `T` is a product `t v` with `t ∈ T`, `v ∈ U`, `T ∩ U = 1`, `U` is nilpotent and `v ↦ vⁿ` is a
  bijection of `U` for every `n ≠ 0` (in the source, `U` is the unipotent part of the Cartan
  subgroup `C_{G0}(T)`);
* the centralizer of `T` in `G0` has finite index in the normalizer of `T` in `G(K)` (finiteness
  of the Weyl group and of the component group);
* `T` is divisible and has finitely many elements of each finite order `n` (it is isomorphic to
  `(K^×)^r`). -/
def TorusPointsStructureStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    ∃ G0 : Subgroup (G.affinePoints (CommAlgCat.of F K)), G0.Normal ∧
      (∀ σ : K ≃ₐ[F] K, ∀ x ∈ G0, σ • x ∈ G0) ∧
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of K)))
        (j : S.toGrp ⟶ GaloisPointComparison.baseChanged F K G)
        (T : Subgroup (G.affinePoints (CommAlgCat.of F K))), IsMaximalTorus j →
        (∀ x, x ∈ T ↔ ∃ s : rationalPoints S.toGrp,
          GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map j s) = x) →
        T ≤ G0 ∧ (∀ x ∈ T, ∀ y ∈ T, x * y = y * x) ∧
        (∀ (S' : CommGroupScheme (Spec (CommRingCat.of K)))
          (j' : S'.toGrp ⟶ GaloisPointComparison.baseChanged F K G)
          (T' : Subgroup (G.affinePoints (CommAlgCat.of F K))), IsMaximalTorus j' →
          (∀ x, x ∈ T' ↔ ∃ s : rationalPoints S'.toGrp,
            GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map j' s) = x) →
          ∃ g ∈ G0, ∀ x, x ∈ T' ↔ g * x * g⁻¹ ∈ T) ∧
        ∃ U : Subgroup (G.affinePoints (CommAlgCat.of F K)),
          (∀ v ∈ U, v ∈ G0 ∧ ∀ t ∈ T, t * v = v * t) ∧
          (∀ x ∈ G0, (∀ t ∈ T, t * x = x * t) → ∃ t ∈ T, ∃ v ∈ U, x = t * v) ∧
          (∀ x ∈ T, x ∈ U → x = 1) ∧
          Finite (Subgroup.normalizer (T : Set (G.affinePoints (CommAlgCat.of F K))) ⧸
            (Subgroup.centralizer (T : Set (G.affinePoints (CommAlgCat.of F K))) ⊓ G0).subgroupOf
              (Subgroup.normalizer (T : Set (G.affinePoints (CommAlgCat.of F K))))) ∧
          Group.IsNilpotent U ∧
          (∀ n : ℕ, n ≠ 0 → Function.Bijective fun v : U => v ^ n) ∧
          (∀ n : ℕ, n ≠ 0 → ∀ t ∈ T, ∃ s ∈ T, s ^ n = t) ∧
          (∀ n : ℕ, n ≠ 0 →
            {t : G.affinePoints (CommAlgCat.of F K) | t ∈ T ∧ t ^ n = 1}.Finite)

end Langlands.Endoscopy.LocalDuality
