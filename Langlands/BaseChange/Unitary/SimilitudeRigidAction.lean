import Langlands.BaseChange.Unitary.SimilitudeSplitRigidity
import Langlands.GroupScheme.Lie.DualNumberKernel
import Mathlib.Algebra.DualNumber

/-! # Rigidity of diagonal conjugation on the infinitesimal kernel -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3500

open AlgebraicGeometry CategoryTheory Matrix
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- The kernel has no nontrivial generalized fixed vectors of length two. -/
def SimilitudeRigidAction {Y Z : Type} [Group Y] [Group Z] (r : Y →* Z) (ψ : Y →* Y) : Prop :=
  ∀ x : Y, r x = 1 → ψ (x⁻¹ * ψ x) = x⁻¹ * ψ x → ψ x = x

section Group

variable {Y Z Y' Z' : Type} [Group Y] [Group Z] [Group Y'] [Group Z']
  {r : Y →* Z} {r' : Y' →* Z'} {ψ : Y →* Y} {ψ' : Y' →* Y'}

theorem SimilitudeRigidAction.of_injective (h : SimilitudeRigidAction r' ψ')
    (j : Y →* Y') (hj : Function.Injective j) (hr : ∀ x, r x = 1 → r' (j x) = 1)
    (he : ∀ x, j (ψ x) = ψ' (j x)) : SimilitudeRigidAction r ψ := by
  intro x hx hh
  apply hj
  rw [he]
  apply h _ (hr x hx)
  simpa only [he, map_mul, map_inv] using congrArg j hh

theorem SimilitudeRigidAction.inner_of_injective {g : Y}
    (j : Y →* Y') (hj : Function.Injective j) (hr : ∀ x, r x = 1 → r' (j x) = 1)
    (h : SimilitudeRigidAction r' (MulAut.conj (j g)).toMonoidHom) :
    SimilitudeRigidAction r (MulAut.conj g).toMonoidHom :=
  h.of_injective j hj hr (fun x => by simp [MulAut.conj_apply])

end Group

variable {E S n : Type} [Field E] [CommRing S] [Algebra E S] [Fintype n] [DecidableEq n]

private theorem dual_matrix_product (x b : Matrix n n (DualNumber S))
    (hx : x.map TrivSqZeroExt.fst = 1) (hb : b.map TrivSqZeroExt.fst = 1) :
    x * b - x = b - 1 := by
  have hz : (x - 1) * (b - 1) = 0 := by
    have aux (y : Matrix n n (DualNumber S)) (hy : y.map TrivSqZeroExt.fst = 1) (i j : n) :
        ((y - 1) i j).fst = 0 := by
      have he := congrFun (congrFun hy i) j
      simp only [Matrix.map_apply, Matrix.one_apply] at he
      rw [Matrix.sub_apply, TrivSqZeroExt.fst_sub, he, Matrix.one_apply]
      split <;> simp
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, aux _ hx, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [DualNumber.snd_mul, aux _ hx, aux _ hb, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero]
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_eq_zero] at hz
  exact hz

private theorem diagonal_commutator (d : n → E) (x b : Matrix n n (DualNumber S))
    (hx : x.map TrivSqZeroExt.fst = 1) (hb : b.map TrivSqZeroExt.fst = 1)
    (h : let g := diagonal (algebraMap E (DualNumber S) ∘ d)
         g * x = x * b * g ∧ g * b = b * g) :
    let g := diagonal (algebraMap E (DualNumber S) ∘ d)
    g * x = x * g := by
  let g := diagonal (algebraMap E (DualNumber S) ∘ d)
  have he : g * x - x * g = (b - 1) * g := by
    rw [h.1, ← sub_mul, dual_matrix_product x b hx hb]
  have hc : g * (g * x - x * g) = (g * x - x * g) * g := by
    rw [he, ← mul_assoc, mul_sub, mul_one, h.2, sub_mul b 1, one_mul]
  change g * x = x * g
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hc i) j
  simp only [g, diagonal_mul, mul_diagonal, Function.comp_apply] at hij ⊢
  by_cases hd : d i = d j
  · rw [hd, mul_comm]
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hd)).map (algebraMap E (DualNumber S))
  have hz : (g * x - x * g) i j = 0 := by
    apply hu.mul_right_inj.mp
    rw [map_sub, sub_mul, hij, mul_comm, sub_self, mul_zero]
  rw [Matrix.sub_apply, sub_eq_zero] at hz
  simpa only [g, diagonal_mul, mul_diagonal, Function.comp_apply] using hz

variable {G : GroupScheme (Spec (CommRingCat.of E))}
  {T : CommGroupScheme (Spec (CommRingCat.of E))}
local notation "P" => CommAlgCat.of E E
local notation "Q" => CommAlgCat.of E (DualNumber S)

set_option maxHeartbeats 600000 in
/-- A split torus element acts rigidly on the kernel over every coefficient algebra. -/
theorem similitudeRigidAction_split [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (t : T.toGrp ⟶ G) (ht : IsSplitTorus T.toGrp)
    (g : G.affinePoints P) (hg : g ∈ (GroupScheme.affinePointsTarget T.toGrp t P).range) :
    let z := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId E (DualNumber S))) g
    SimilitudeRigidAction (Lie.reduction G (A := S)) (MulAut.conj z).toMonoidHom := by
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement E G inferInstance inferInstance
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  obtain ⟨σ, hσ, hdiag⟩ := StronglyRegularTorusPoint.exists_rationalDiagonal ρ t ht
  obtain ⟨d, hd⟩ : ∃ d : Fin N → E, (σ.affineMatrix P g : Matrix (Fin N) (Fin N) E) =
      diagonal d := by
    obtain ⟨a, rfl⟩ := hg
    obtain ⟨u, hu⟩ := hdiag (FlagCore.baseAffineTestIso.hom ≫ a)
    rw [FlagCore.rationalMatrix_baseAffineTestIso, MatrixRepresentation.affineMatrix_restrict] at hu
    exact ⟨_, hu⟩
  intro z x hx hh
  let b := x⁻¹ * (z * x * z⁻¹)
  have hb : Lie.reduction G b = 1 := by simp [b, hx]
  have h₁ : z * x = x * b * z := by unfold b; group
  have h₂ : z * b = b * z := mul_inv_eq_iff_eq_mul.mp hh
  let M (y : G.affinePoints Q) := (σ.affineMatrix Q y : Matrix (Fin N) (Fin N) (DualNumber S))
  have hm (y : G.affinePoints Q) (hy : Lie.reduction G y = 1) : (M y).map TrivSqZeroExt.fst = 1 := by
    have he := congrArg (σ.affineMatrix (CommAlgCat.of E S)) hy
    change σ.affineMatrix (CommAlgCat.of E S) ((algSpec (CommRingCat.of E)).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom E S S)).op ≫ y) = _ at he
    rw [σ.affineMatrix_naturality, map_one] at he
    exact congrArg Units.val he
  have hz : M z = diagonal (algebraMap E (DualNumber S) ∘ d) := matrix_on_test σ g d hd Q
  have hM (u v : G.affinePoints Q) : M (u * v) = M u * M v := by simp only [M, map_mul, Units.val_mul]
  have hc : M z * M x = M x * M z := by
    have he := congrArg M h₁
    have he' := congrArg M h₂
    simp only [hM, hz] at he he' ⊢
    exact diagonal_commutator d _ _ (hm x hx) (hm b hb) ⟨he, he'⟩
  change z * x * z⁻¹ = x
  rw [mul_inv_eq_iff_eq_mul]
  apply (cancel_mono σ.hom.hom).mp
  apply (GeneralLinear.affinePointsEquiv (Fin N) (CommRingCat.of E) Q).injective
  apply Units.ext
  change M (z * x) = M (x * z)
  rw [hM, hM, hc]

end Langlands.BaseChange.Unitary
