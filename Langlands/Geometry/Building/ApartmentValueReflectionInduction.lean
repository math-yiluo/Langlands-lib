import Langlands.Geometry.Building.KPBuilding
import Mathlib.LinearAlgebra.RootSystem.Base

/-! # Propagating root values at a point from simple roots by reflections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ}

/-- Values at a point propagate from the simple roots of a reduced root datum to all of its
roots. Let `r` send the roots of `R` to characters of `S` compatibly with negation, let `Q` be
a subgroup of `G(k)` and `Z` a set of values. Suppose that for each simple root `a` some
`n ∈ N(k) ∩ Q` fixes `o` and acts on the image of `r` by the reflection in `a`, and that
`o_{r a}(X) ∈ Z` for all `X ∈ U_{r a}(k) ∩ Q` with `X ≠ 1`. Then `o_{r j}(X) ∈ Z` for every
root `j` and every `X ∈ U_{r j}(k) ∩ Q` with `X ≠ 1`. -/
theorem val_mem_of_simple (D : KPApartmentData i ω) (o : D.Apartment)
    (Q : Subgroup (rationalPoints G)) (Z : Set (WithTop ℝ))
    {J M N : Type*} [Finite J] [AddCommGroup M] [AddCommGroup N]
    (R : RootDatum J M N) [R.IsReduced] (bs : R.Base) (r : J → characterLattice S)
    (hneg : ∀ j, r (R.reflectionPerm j j) = -r j)
    (hsimple : ∀ a ∈ bs.support, ∀ X ∈ rootGroupPoints i (r a), X ∈ Q → X ≠ 1 →
      o.val (r a) X ∈ Z)
    (hrefl : ∀ a ∈ bs.support, ∃ n : normalizerPoints i, (n : rationalPoints G) ∈ Q ∧
      n • o = o ∧ ∀ j, weylAction i n (r j) = r (R.reflectionPerm a j))
    (j : J) {X : rationalPoints G} (hX : X ∈ rootGroupPoints i (r j)) (hXQ : X ∈ Q)
    (hX1 : X ≠ 1) : o.val (r j) X ∈ Z := by
  have key : ∀ j, ∃ n : normalizerPoints i, (n : rationalPoints G) ∈ Q ∧ n • o = o ∧
      ∃ a ∈ bs.support, weylAction i n (r j) = r a := by
    intro j
    refine bs.induction_reflect (p := fun j => ∃ n : normalizerPoints i,
      (n : rationalPoints G) ∈ Q ∧ n • o = o ∧ ∃ a ∈ bs.support, weylAction i n (r j) = r a)
      j ?_ ?_ ?_
    · rintro j ⟨n, hnQ, hno, a, ha, hna⟩
      obtain ⟨m, hmQ, hmo, hm⟩ := hrefl a ha
      refine ⟨m * n, Q.mul_mem hmQ hnQ, by rw [mul_smul, hno, hmo], a, ha, ?_⟩
      rw [map_mul, LinearEquiv.mul_apply, hneg, map_neg, hna, ← hneg, hm,
        R.reflectionPerm_self]
    · intro a ha
      exact ⟨1, Q.one_mem, one_smul _ _, a, ha, by rw [map_one]; rfl⟩
    · rintro j' a ⟨n, hnQ, hno, b, hb, hnb⟩ ha
      obtain ⟨m, hmQ, hmo, hm⟩ := hrefl a ha
      refine ⟨n * m, Q.mul_mem hnQ hmQ, by rw [mul_smul, hmo, hno], b, hb, ?_⟩
      rw [map_mul, LinearEquiv.mul_apply, hm, R.reflectionPerm_self, hnb]
  obtain ⟨n, hnQ, hno, a, ha, hna⟩ := key j
  have hconj := conj_mem_rootGroupPoints n hX
  rw [hna] at hconj
  have hinv : n⁻¹ • o = o := by rw [inv_smul_eq_iff, hno]
  have hval : o.val (r j) X =
      o.val (r a) ((n : rationalPoints G) * X * (n : rationalPoints G)⁻¹) := by
    conv_lhs => rw [← hinv]
    rw [val_smul, RootFunctionFamily.smul_apply, inv_inv, hna, Subgroup.coe_inv, inv_inv]
  rw [hval]
  refine hsimple a ha _ hconj (Q.mul_mem (Q.mul_mem hnQ hXQ) (Q.inv_mem hnQ)) ?_
  intro h
  apply hX1
  rw [mul_inv_eq_one, mul_eq_left] at h
  exact h

end KPApartmentData

end Langlands.Geometry.Building
