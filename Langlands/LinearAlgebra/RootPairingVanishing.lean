import Langlands.LinearAlgebra.RootLinePolynomialHarmonic

/-! # Root pairings of vanishing roots -/

open Function Module Set Submodule

noncomputable section

namespace Langlands.LinearAlgebra

variable {K M N ρ : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ρ K M N)

/-- The roots vanishing at a point of the coroot space form a root pairing
with the ambient perfect pairing. -/
def vanishingRootPairing (s : N) : RootPairing {i : ρ // P.root' i s = 0} K M N where
  toLinearMap := P.toLinearMap
  isPerfPair_toLinearMap := P.isPerfPair_toLinearMap
  root := (Function.Embedding.subtype _).trans P.root
  coroot := (Function.Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm i := (P.reflectionPerm i).subtypeEquiv fun j ↦ by
    have h := congrArg (fun r : M ↦ P.toLinearMap r s) (P.reflectionPerm_root i j)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      i.2, smul_zero, sub_zero] at h
    change P.toLinearMap (P.root j) s = 0 ↔ P.toLinearMap (P.root (P.reflectionPerm i j)) s = 0
    rw [h]
  reflectionPerm_root i j := P.reflectionPerm_root i j
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i j

@[simp]
theorem vanishingRootPairing_coreflection (s : N) (i : {i : ρ // P.root' i s = 0}) :
    (vanishingRootPairing P s).coreflection i = P.coreflection i :=
  rfl

variable [CharZero K]

theorem rootForm_eq_nonzero_smul_of_span_eq {i j : ρ}
    (h : K ∙ P.root i = K ∙ P.root j) :
    ∃ a : K, a ≠ 0 ∧ P.root' i = a • P.root' j := by
  have hi : P.root i ∈ K ∙ P.root j := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hi
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact P.ne_zero i (by simpa using ha.symm)
  refine ⟨a, ha0, ?_⟩
  change P.toLinearMap (P.root i) = a • P.toLinearMap (P.root j)
  rw [← ha, map_smul]

noncomputable instance [Finite ρ] (s : N) :
    Fintype {j : RootLines P // rootLineForm P j s = 0} :=
  Fintype.ofFinite _

/-- A root line of the vanishing pairing is an ambient root line whose
representative vanishes on the given point. -/
def vanishingRootLineEquiv (s : N) :
    RootLines (vanishingRootPairing P s) ≃ {j : RootLines P // rootLineForm P j s = 0} where
  toFun x := by
    let i := rootLineRepresentative (vanishingRootPairing P s) x
    have hi : K ∙ P.root i.1 = x.1 := span_rootLineRepresentative (vanishingRootPairing P s) x
    let y : RootLines P := ⟨x.1, i.1, hi⟩
    refine ⟨y, ?_⟩
    obtain ⟨a, _, ha⟩ := rootForm_eq_nonzero_smul_of_span_eq P
      ((span_rootLineRepresentative P y).trans hi.symm)
    change P.root' (rootLineRepresentative P y) s = 0
    rw [ha, LinearMap.smul_apply, i.2, smul_zero]
  invFun y :=
    ⟨y.1.1, ⟨rootLineRepresentative P y.1, y.2⟩, span_rootLineRepresentative P y.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

open Langlands.Algebra MvPolynomial

/-- The product indexed by ambient root lines vanishing at a point is
harmonic for a form invariant under the ambient coroot reflections. -/
theorem bilinFormPolynomialLaplacian_vanishingRootLineProduct_eq_zero
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite ρ]
    (s : N) (coord : Basis ι K N) (B : LinearMap.BilinForm K N) (hB : B.Nondegenerate)
    (b : Basis κ K N) (hPres : ∀ i x y, B (P.coreflection i x) (P.coreflection i y) = B x y) :
    bilinFormPolynomialLaplacian coord B hB b
      (hyperplaneProductPolynomial coord (fun j : {j : RootLines P // rootLineForm P j s = 0} ↦
        rootLineForm P j.1)) = 0 := by
  classical
  let Q := vanishingRootPairing P s
  let e := vanishingRootLineEquiv P s
  let l (j : {j : RootLines P // rootLineForm P j s = 0}) := rootLineForm P j.1
  have hform (j : RootLines Q) : ∃ a : K, a ≠ 0 ∧ rootLineForm Q j = a • l (e j) := by
    apply rootForm_eq_nonzero_smul_of_span_eq P
    exact (span_rootLineRepresentative Q j).trans (span_rootLineRepresentative P (e j).1).symm
  choose a ha0 ha using hform
  have hprod : hyperplaneProductPolynomial coord (rootLineForm Q) =
      (∏ j, a j) • hyperplaneProductPolynomial coord l := by
    simp only [hyperplaneProductPolynomial, ha, map_smul, smul_eq_C_mul, Finset.prod_mul_distrib,
      ← map_prod]
    rw [show (∏ j, linearFormPolynomial coord (l (e j))) =
        ∏ j, linearFormPolynomial coord (l j) from e.prod_comp (linearFormPolynomial coord ∘ l)]
  have h := bilinFormPolynomialLaplacian_rootLineProduct_eq_zero Q coord B hB b
    (fun i ↦ hPres i)
  rw [hprod] at h
  simp only [bilinFormPolynomialLaplacian, Derivation.map_smul, ← Finset.smul_sum] at h
  exact (smul_eq_zero.mp h).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j)

end Langlands.LinearAlgebra
