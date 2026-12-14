import Langlands.Representation.RealReductive.ZuckermanCochainVanishing
import Langlands.Representation.RealReductive.ZuckermanMultiplicityWeights
import Mathlib.LinearAlgebra.StdBasis

/-! # Leading terms with a finite-dimensional test module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V F J M : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F] [Fintype J] (z : Basis M ℂ V) (b : Basis J ℂ F)

/-- Matrix units with finite-dimensional source and arbitrary target. -/
def homCoefficientBasis : Basis (M × J) ℂ (F →ₗ[ℂ] V) :=
  ((Pi.basis fun _ : J => z).reindex
    ((Equiv.sigmaEquivProd J M).trans (Equiv.prodComm _ _))).map (b.constr ℂ)

theorem homCoefficientBasis_apply (m : M) (j : J) :
    homCoefficientBasis z b (m,j) = (b.coord j).smulRight (z m) := by
  classical
  apply b.ext
  intro k
  rw [homCoefficientBasis, Basis.map_apply, Basis.reindex_apply, Pi.basis_apply,
    Basis.constr_basis, LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self]
  change (Pi.single j (z m) : J → V) k = _
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

theorem homCoefficientBasis_coord (m : M) (j : J) (f : F →ₗ[ℂ] V) :
    (homCoefficientBasis z b).coord (m,j) f = z.coord m (f (b j)) := rfl

variable (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ F)
  (t : LieSubalgebra ℂ L) (w : M → t →ₗ[ℂ] ℂ) (β : J → t →ₗ[ℂ] ℂ)
  (hz : ∀ m (X : t), π (X : L) (z m) = w m X • z m)
  (hb : ∀ j (X : t), τ (X : L) (b j) = β j X • b j)

include hz hb in
theorem homCoefficientBasis_weight (u : M × J) (X : t) :
    BGChase.homLie τ π (X : L) (homCoefficientBasis z b u) =
      (w u.1 - β u.2) X • homCoefficientBasis z b u := by
  classical
  refine (mem_lieHomWeightSpace (d := BGChase.homLie τ π) (χ := w u.1 - β u.2) (v := homCoefficientBasis z b u)).mp ?_ X
  rw [hom_mem_weight_iff π τ t b β hb]
  intro j
  rw [homCoefficientBasis_apply, LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply]
  split
  · rename_i h
    subst j
    rw [one_smul, sub_add_cancel]
    exact mem_lieHomWeightSpace.mpr (hz _)
  · simp

/-- For distinct target indices the source action makes no contribution. -/
theorem homCoefficientBasis_entry (X : L) (u v : M × J) (hne : u.1 ≠ v.1) :
    (homCoefficientBasis z b).coord v (BGChase.homLie τ π X (homCoefficientBasis z b u)) ≠ 0 ↔
      z.coord v.1 (π X (z u.1)) ≠ 0 ∧ v.2 = u.2 := by
  classical
  rw [homCoefficientBasis_coord, BGChase.homLie_apply, homCoefficientBasis_apply,
    LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_sub, map_smul, map_smul, map_smul]
  simp [Basis.coord_apply, hne, Finsupp.single_apply, eq_comm, and_comm]

section Vanishing

variable {I K T : Type*} (a : I → L) (c : Basis I ℂ (L ⧸ t.toSubmodule))
  (hc : ∀ i, t.toSubmodule.mkQ (a i) = c i) (α : I → t →ₗ[ℂ] ℂ)
  (ha : ∀ i (Y : t), quotientAd t Y (c i) = α i Y • c i)
  (Z : Basis (K → ℕ) ℂ V) (wt : (K → ℕ) → t →ₗ[ℂ] ℂ)
  (hZ : ∀ m (X : t), π (X : L) (Z m) = wt m X • Z m)

/-- Weight bases on the quotient and on both modules induce one for the Hom cochains. -/
def homCochainFrame : CochainFrame (BGChase.homLie τ π) t I K J where
  b := c
  a := a
  ha := hc
  α := α
  hb := ha
  z := homCoefficientBasis Z b
  η u := wt u.1 - β u.2
  hz := homCoefficientBasis_weight Z b π τ t wt β hZ hb

variable [Fintype I] [LinearOrder I] [DecidableEq K] [Fintype K] [Fintype T] [LinearOrder T]
  (s : T ↪ I) (p : T ↪ K)
  (hf : ∀ χ : t →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))

include hb hZ ha hc hf in
theorem hom_vanish_below
    (hw : ∀ r m, wt (m + Pi.single (p r) 1) = α (s r) + wt m)
    (hl : ∀ i (u v : K → ℕ), (∑ k, u k) < ∑ k, v k →
      (Z.coord v (π (a i) (Z u)) ≠ 0 ↔ ∃ r, i = s r ∧ v = u + Pi.single (p r) 1))
    (n : ℕ) (hn : n < Fintype.card T) :
    Subsingleton (relativeLieAlgebraCohomology (BGChase.homLie τ π) t n) := by
  let B := homCochainFrame b π τ t β hb a c hc α ha Z wt hZ
  refine B.vanish_below s p (fun χ => (hom_weight_formula π τ t b β hb hf χ).1) ?_ ?_ n hn
  · intro r m j
    change wt (m + Pi.single (p r) 1) - β j = α (s r) + (wt m - β j)
    rw [hw, add_sub_assoc]
  · intro i u v huv
    have hne : u.1 ≠ v.1 := fun h => huv.ne (by rw [h])
    exact (homCoefficientBasis_entry Z b π τ (a i) u v hne).trans (by
      rw [hl _ _ _ huv, Raises]
      aesop)

include hb hZ ha hc hf in
theorem hom_vanish_above
    (hw : ∀ r m, wt m = α (s r) + wt (m + Pi.single (p r) 1))
    (hl : ∀ i (u v : K → ℕ), (∑ k, u k) < ∑ k, v k →
      (Z.coord u (π (a i) (Z v)) ≠ 0 ↔ ∃ r, i = s r ∧ v = u + Pi.single (p r) 1))
    (n : ℕ) (hn : Fintype.card I < n + Fintype.card T) :
    Subsingleton (relativeLieAlgebraCohomology (BGChase.homLie τ π) t n) := by
  let B := homCochainFrame b π τ t β hb a c hc α ha Z wt hZ
  refine B.vanish_above s p (fun χ => (hom_weight_formula π τ t b β hb hf χ).1) ?_ ?_ n hn
  · intro r m j
    change wt m - β j = α (s r) + (wt (m + Pi.single (p r) 1) - β j)
    rw [hw r m, add_sub_assoc]
  · intro i u v huv
    have hne : u.1 ≠ v.1 := fun h => huv.ne (by rw [h])
    exact (homCoefficientBasis_entry Z b π τ (a i) v u hne.symm).trans (by
      rw [hl _ _ _ huv, Raises]
      aesop)

end Vanishing

end Langlands.RealReductive.Zuckerman
