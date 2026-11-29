import Langlands.FieldTheory.CyclicQuinticTripleProduct
import Langlands.LinearAlgebra.QuadraticFormCommonZero
import Mathlib.Algebra.Lie.OfAssociative

/-! # Two Lie algebra equations for a cyclic quintic orbit -/

namespace Langlands.Lie

universe u v w

private theorem exists_ne_zero_of_quinticQuadratic {k : Type u} {L : Type v} {M : Type w}
    [Field k] [CharZero k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (hL : Module.finrank k L = 5) (hsquare : ∀ a : k, ∃ t : k, t ^ 2 = a)
    (hM : 15 < Module.finrank k M) (Q : QuadraticMap k M L) :
    ∃ x : M, x ≠ 0 ∧ Q x = 0 := by
  let b := Module.finBasisOfFinrankEq k L hL
  obtain ⟨x, hx, hzero⟩ := Langlands.QuadraticForms.quadraticFormCommonZero k hsquare 5 M
    (fun i => (b.coord i).compQuadraticMap Q) (by
      norm_num [Finset.sum_range_succ]
      exact hM)
  refine ⟨x, hx, b.repr.injective ?_⟩
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact hzero i

/-- The two vanishing equations for a quintic orbit admit a nonzero solution satisfying
a chosen predicate `P`. The subspaces supply vectors satisfying `P`, including the
affine family used when the first solution fails the second equation. -/
def LieQuinticOrbitEquationsStatement : Prop :=
  ∀ (k : Type u) (L : Type v) (V : Type w) [Field k] [CharZero k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [LieRing V] [LieAlgebra L V]
    [Module k V] [IsScalarTower k L V] [FiniteDimensional L V],
    Module.finrank k L = 5 → (∀ a : k, ∃ t : k, t ^ 2 = a) →
    (∀ a : k, ∃ t : k, t ^ 3 = a) →
    ∀ (τ : L ≃ₐ[k] L) (σ : V ≃ₗ[k] V) (B : LinearMap.BilinForm L V) (P : V → Prop),
      τ ≠ 1 → (∀ a x, σ (a • x) = τ a • σ x) →
      (∀ x y, σ ⁅x, y⁆ = ⁅σ x, σ y⁆) →
      (∀ x y, B x y = B y x) → (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
      (∃ U : Submodule L V, 4 ≤ Module.finrank L U ∧ ∀ x ∈ U, P x) →
      (∀ z : V, z ≠ 0 → P z → B z (σ z) = 0 → B (σ z) ⁅z, σ (σ z)⁆ ≠ 0 →
        ∃ W : Submodule L V, 6 ≤ Module.finrank L W ∧ ∀ x ∈ W,
          P x ∧ (∀ a : L, P (z + a • x)) ∧
          B z (σ x) = 0 ∧ B x (σ x) = 0 ∧ ⁅z, x⁆ = 0 ∧ ⁅z, σ x⁆ = 0) →
      ∃ y : V, y ≠ 0 ∧ P y ∧ B y (σ y) = 0 ∧ B (σ y) ⁅y, σ (σ y)⁆ = 0

theorem lieQuinticOrbitEquations : LieQuinticOrbitEquationsStatement.{u, v, w} := by
  intro k L V _ _ _ _ _ _ _ _ _ _ _ hL hsquare hcube τ σ B P hτ hσs hσb hsymm hinv hU hW
  rcases hU with ⟨U, hUdim, hUext⟩
  have : FiniteDimensional k U := FiniteDimensional.trans k L U
  let Bk := B.restrictScalars₁₂ k k
  let iU := U.subtype.restrictScalars k
  let Q := LinearMap.BilinMap.toQuadraticMap (Bk.compl₁₂ iU (σ.toLinearMap.comp iU))
  have hUdim' : 15 < Module.finrank k U := by
    rw [← Module.finrank_mul_finrank k L U, hL]
    omega
  obtain ⟨z', hz', hpair⟩ := exists_ne_zero_of_quinticQuadratic hL hsquare hUdim' Q
  let z : V := z'
  have hz : z ≠ 0 := fun h => hz' (Subtype.ext h)
  have hext := hUext z z'.2
  change B z (σ z) = 0 at hpair
  by_cases htriple : B (σ z) ⁅z, σ (σ z)⁆ = 0
  · exact ⟨z, hz, hext, hpair, htriple⟩
  obtain ⟨W, hWdim, hWmem⟩ := hW z hz hext hpair htriple
  let rightBracket (x : V) : V →ₗ[L] V := -(LieAlgebra.ad L V x)
  have hrb (x y : V) : rightBracket x y = ⁅y, x⁆ := by
    simp only [rightBracket, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew]
  let c : W →ₗ[L] (Fin 2 → L) := LinearMap.pi <| fun i =>
    Fin.cases ((B (σ z)).comp W.subtype)
      (fun _ => (B (σ z)).comp ((rightBracket (σ (σ z))).comp W.subtype)) i
  have hker := c.finrank_range_add_finrank_ker
  have hrange : Module.finrank L c.range ≤ 2 := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le c.range
  have : FiniteDimensional k c.ker := FiniteDimensional.trans k L c.ker
  let iK := W.subtype.comp c.ker.subtype
  let iKk := iK.restrictScalars k
  let d := ((rightBracket (σ (σ z))).comp iK).restrictScalars k
  let Q' := LinearMap.BilinMap.toQuadraticMap (Bk.compl₁₂ (σ.toLinearMap.comp iKk) d)
  have hKdim : 15 < Module.finrank k c.ker := by
    rw [← Module.finrank_mul_finrank k L c.ker, hL]
    omega
  obtain ⟨s', hs', hquadratic⟩ := exists_ne_zero_of_quinticQuadratic hL hsquare hKdim Q'
  let s : V := iK s'
  have hs : s ≠ 0 := fun h => hs' (Subtype.ext (Subtype.ext h))
  have hsW : s ∈ W := (s' : W).2
  obtain ⟨hsext, hext', hzs, hss, _, hbrσ⟩ := hWmem s hsW
  have hc : c s' = 0 := LinearMap.mem_ker.mp s'.2
  have hsz : B (σ z) s = 0 := congrFun hc 0
  have hlinear : B (σ z) ⁅s, σ (σ z)⁆ = 0 := by
    have h : B (σ z) (rightBracket (σ (σ z)) s) = 0 := congrFun hc 1
    rwa [hrb] at h
  change B (σ s) (rightBracket (σ (σ z)) s) = 0 at hquadratic
  rw [hrb] at hquadratic
  by_cases hsTriple : B (σ s) ⁅s, σ (σ s)⁆ = 0
  · exact ⟨s, hs, hsext, hss, hsTriple⟩
  obtain ⟨t, ht⟩ := Langlands.FieldTheory.cyclicQuinticTripleProduct k L hL hcube τ hτ
    (-B (σ z) ⁅z, σ (σ z)⁆ / B (σ s) ⁅s, σ (σ s)⁆)
  let y := z + t • s
  have hbr' : ⁅σ z, σ (σ s)⁆ = 0 := by
    rw [← hσb, hbrσ, map_zero]
  have hbrσ' : ⁅σ s, z⁆ = 0 := by rw [← lie_skew, hbrσ, neg_zero]
  have hpair' : B y (σ y) = 0 := by
    simp only [y, map_add, hσs, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hpair, hzs, hsymm s (σ z), hsz, hss, smul_zero, add_zero]
  have htriple' : B (σ y) ⁅y, σ (σ y)⁆ = 0 := by
    have h0 (x : V) : B (σ z) ⁅x, σ (σ s)⁆ = 0 := by
      rw [hsymm (σ z), hinv, ← lie_skew (σ (σ s)) (σ z), hbr', neg_zero, map_zero]
    have h1 (x : V) : B (σ s) ⁅z, x⁆ = 0 := by
      rw [← hinv, hbrσ', map_zero, LinearMap.zero_apply]
    simp only [y, map_add, hσs, add_lie, lie_add, smul_lie, lie_smul,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, h0, h1, hlinear,
      hquadratic, smul_eq_mul, mul_zero, add_zero, zero_add]
    calc
      _ = B (σ z) ⁅z, σ (σ z)⁆ +
            (t * τ t * τ (τ t)) * B (σ s) ⁅s, σ (σ s)⁆ := by ring
      _ = 0 := by rw [ht, div_mul_cancel₀ _ hsTriple, add_neg_cancel]
  have hy : y ≠ 0 := by
    intro hy0
    have hzrel : z = -(t • s) := eq_neg_of_add_eq_zero_left hy0
    have hzz : ⁅z, σ z⁆ = 0 := calc
      ⁅z, σ z⁆ = ⁅z, σ (-(t • s))⁆ := congrArg (fun x : V => ⁅z, σ x⁆) hzrel
      _ = 0 := by rw [map_neg, hσs, lie_neg, lie_smul, hbrσ, smul_zero, neg_zero]
    apply htriple
    rw [← hinv, ← lie_skew (σ z) z, hzz, neg_zero, map_zero, LinearMap.zero_apply]
  exact ⟨y, hy, hext' t, hpair', htriple'⟩

end Langlands.Lie
