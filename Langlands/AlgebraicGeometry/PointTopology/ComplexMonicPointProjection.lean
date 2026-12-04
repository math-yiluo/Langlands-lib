import Langlands.AlgebraicGeometry.PointTopology.FiniteAffinePointFibers
import Langlands.AlgebraicGeometry.PointTopology.NormedFinitePointProper
import Langlands.Analysis.ComplexMonicRootBranches
import Langlands.Analysis.ComplexMonicRootProjection
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Monic root models of finite affine complex point maps -/

noncomputable section

open Function Polynomial Set
open Langlands.Analysis

namespace Langlands.AlgebraicGeometry.PointTopology.AlgPoint

variable {n : ℕ}

set_option hygiene false in
local notation "𝔸" => MvPolynomial (Fin n) ℂ

local instance : IsIntegrallyClosed 𝔸 := UniqueFactorizationMonoid.instIsIntegrallyClosed

variable (P : Polynomial 𝔸)

private theorem restrict_adjoinRoot_point (a : AlgPoint ℂ (AdjoinRoot P) ℂ) :
    a.toAlgHom.toRingHom.comp (AdjoinRoot.of P) =
      MvPolynomial.eval (fun i => a (AdjoinRoot.of P (MvPolynomial.X i))) := by
  have h : a.toAlgHom.comp (IsScalarTower.toAlgHom ℂ 𝔸 (AdjoinRoot P)) =
      MvPolynomial.aeval (fun i => a (AdjoinRoot.of P (MvPolynomial.X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  exact congrArg AlgHom.toRingHom h

private def asRoot (a : AlgPoint ℂ (AdjoinRoot P) ℂ) :
    {v : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial P v.1).IsRoot v.2} := by
  refine ⟨(fun i => a (AdjoinRoot.of P (MvPolynomial.X i)), a (AdjoinRoot.root P)), ?_⟩
  have hr := congrArg a.toAlgHom.toRingHom (AdjoinRoot.eval₂_root P)
  rwa [Polynomial.hom_eval₂, map_zero, restrict_adjoinRoot_point P a, ← Polynomial.eval_map] at hr

private def rootAsPoint
    (v : {v : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial P v.1).IsRoot v.2}) :
    AlgPoint ℂ (AdjoinRoot P) ℂ :=
  ofAlgHom (AdjoinRoot.liftAlgHom P (MvPolynomial.aeval v.val.1) v.val.2
    (by
      have h := v.property
      simp only [Polynomial.IsRoot.def, Polynomial.eval_map] at h
      simp only [MvPolynomial.coe_aeval_eq_eval]
      exact h))

/-- The complex points of a monic presentation have the root-locus topology
in the product of the parameter space and the complex root coordinate. -/
def adjoinRootPointHomeomorph :
    AlgPoint ℂ (AdjoinRoot P) ℂ ≃ₜ
      {v : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial P v.1).IsRoot v.2} where
  toFun := asRoot P
  invFun := rootAsPoint P
  left_inv a := by
    apply AlgPoint.ext
    intro b
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    change (AdjoinRoot.liftAlgHom _ _ _ _ : AdjoinRoot P →ₐ[ℂ] ℂ) (AdjoinRoot.mk P q) =
      a.toAlgHom (AdjoinRoot.mk P q)
    have key : a.toAlgHom (AdjoinRoot.mk P q) =
        q.eval₂ (a.toAlgHom.toRingHom.comp (AdjoinRoot.of P)) (a (AdjoinRoot.root P)) := by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
      exact Polynomial.hom_eval₂ q (AdjoinRoot.of P) a.toAlgHom.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.liftAlgHom_mk, key, restrict_adjoinRoot_point P a]
    rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change (AdjoinRoot.liftAlgHom _ _ _ _ : AdjoinRoot P →ₐ[ℂ] ℂ)
        (AdjoinRoot.of P (MvPolynomial.X i)) = v.val.1 i
      rw [AdjoinRoot.liftAlgHom_of, MvPolynomial.aeval_X]
    · exact AdjoinRoot.liftAlgHom_root _ _ _ _
  continuous_toFun := by
    exact (continuous_pi fun i => continuous_eval (AdjoinRoot.of P (MvPolynomial.X i))).prodMk
      (continuous_eval (AdjoinRoot.root P)) |>.subtype_mk _
  continuous_invFun := (continuous_iff _).mpr (fun b => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    change Continuous fun v => (AdjoinRoot.liftAlgHom _ _ _ _ : AdjoinRoot P →ₐ[ℂ] ℂ)
      (AdjoinRoot.mk P q)
    simp only [AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_eq_sum_range, MvPolynomial.coe_aeval_eq_eval]
    exact continuous_finsetSum _ (fun j _ =>
      ((MvPolynomial.continuous_eval (q.coeff j)).comp continuous_subtype_val.fst).mul
        (continuous_subtype_val.snd.pow j)))

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
variable [Algebra 𝔸 B] [IsScalarTower ℂ 𝔸 B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B]

/-- The map from the monic model of an integral element to the ambient affine algebra. -/
def adjoinMinpolyToAlgebra (b : B) : AdjoinRoot (minpoly 𝔸 b) →ₐ[ℂ] B :=
  AdjoinRoot.liftAlgHom _ (IsScalarTower.toAlgHom ℂ 𝔸 B) b (minpoly.aeval 𝔸 b)

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
@[simp]
theorem adjoinMinpolyToAlgebra_of (b : B) (a : 𝔸) :
    adjoinMinpolyToAlgebra b (AdjoinRoot.of _ a) = algebraMap 𝔸 B a :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
@[simp]
theorem adjoinMinpolyToAlgebra_root (b : B) :
    adjoinMinpolyToAlgebra (n := n) b (AdjoinRoot.root _) = b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem injective_adjoinMinpolyToAlgebra (b : B) :
    Injective (adjoinMinpolyToAlgebra (n := n) b) := by
  apply (injective_iff_map_eq_zero (adjoinMinpolyToAlgebra (n := n) b)).mpr
  intro u hu
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective u
  apply AdjoinRoot.mk_eq_zero.mpr
  apply minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := 𝔸) b)
  exact hu

/-- The map of complex points to the monic model of an integral element. -/
def toMinpolyRootLocus (b : B) :=
  adjoinRootPointHomeomorph (minpoly 𝔸 b) ∘
    precomp (S := ℂ) (adjoinMinpolyToAlgebra b)

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
@[simp]
theorem toMinpolyRootLocus_fst (b : B) (y : AlgPoint ℂ B ℂ) (i : Fin n) :
    (toMinpolyRootLocus b y).val.1 i = y (algebraMap 𝔸 B (MvPolynomial.X i)) := by
  change y (adjoinMinpolyToAlgebra b (AdjoinRoot.of _ (MvPolynomial.X i))) = _
  rw [adjoinMinpolyToAlgebra_of]

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
@[simp]
theorem toMinpolyRootLocus_snd (b : B) (y : AlgPoint ℂ B ℂ) :
    (toMinpolyRootLocus (n := n) b y).val.2 = y b := by
  change y (adjoinMinpolyToAlgebra (n := n) b (AdjoinRoot.root _)) = _
  rw [adjoinMinpolyToAlgebra_root]

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
theorem continuous_toMinpolyRootLocus (b : B) : Continuous (toMinpolyRootLocus (n := n) b) :=
  (adjoinRootPointHomeomorph (minpoly 𝔸 b)).continuous.comp (continuous_precomp _)

theorem toMinpolyRootLocus_closed_surjective (b : B) :
    IsClosedMap (toMinpolyRootLocus (n := n) b) ∧ Surjective (toMinpolyRootLocus (n := n) b) := by
  let C := AdjoinRoot (minpoly 𝔸 b)
  let f := adjoinMinpolyToAlgebra (n := n) b
  let _ : Algebra C B := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ C B := IsScalarTower.of_algebraMap_eq
    (fun a => (f.commutes a).symm)
  have : IsScalarTower 𝔸 C B := IsScalarTower.of_algebraMap_eq
    (fun a => (adjoinMinpolyToAlgebra_of b a).symm)
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite 𝔸 C B
  have : Module.Finite 𝔸 C :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := 𝔸) b)).finite_adjoinRoot
  have : Algebra.FiniteType ℂ C := Algebra.FiniteType.trans (S := 𝔸) inferInstance inferInstance
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := 𝔸) inferInstance inferInstance
  have hproper := isProperMap_precomp_of_moduleFinite (R := ℂ) (A := C) (B := B) (L := ℂ)
  have hsurj := surjective_precomp_of_injective_integral (A := C) (B := B)
    (injective_adjoinMinpolyToAlgebra b)
  exact ⟨(adjoinRootPointHomeomorph (minpoly 𝔸 b)).isClosedMap.comp hproper.isClosedMap,
    (adjoinRootPointHomeomorph (minpoly 𝔸 b)).surjective.comp hsurj⟩

/-- A finite dominant map from an integral affine complex scheme to complex affine space
induces an open map of complex point spaces. -/
theorem isOpenMap_finiteAffineProjection :
    IsOpenMap (fun y : AlgPoint ℂ B ℂ => fun i : Fin n => y (algebraMap 𝔸 B (MvPolynomial.X i))) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨b, hb⟩ := exists_separating_element_in_fiber (A := 𝔸) y
  let p := minpoly 𝔸 b
  let T := {v : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial p v.1).IsRoot v.2}
  obtain ⟨hmc, hms⟩ := toMinpolyRootLocus_closed_surjective (n := n) b
  let V : Set T := (toMinpolyRootLocus (n := n) b '' Uᶜ)ᶜ
  have hV : IsOpen V := (hmc _ hU.isClosed_compl).isOpen_compl
  have hyV : toMinpolyRootLocus (n := n) b y ∈ V := by
    rintro ⟨z, hz, he⟩
    have h₁ : precomp (S := ℂ) (IsScalarTower.toAlgHom ℂ 𝔸 B) z =
        precomp (IsScalarTower.toAlgHom ℂ 𝔸 B) y := by
      change z.toAlgHom.comp (IsScalarTower.toAlgHom ℂ 𝔸 B) =
        y.toAlgHom.comp (IsScalarTower.toAlgHom ℂ 𝔸 B)
      apply MvPolynomial.algHom_ext
      intro i
      have h := congrArg (fun t : T => t.val.1 i) he
      simp only [toMinpolyRootLocus_fst] at h
      simpa only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgPoint.toAlgHom_apply]
        using h
    have h₂ : z b = y b := by
      have h := congrArg (fun t : T => t.val.2) he
      simpa only [toMinpolyRootLocus_snd] using h
    exact hz ((hb z h₁ h₂).symm ▸ hy)
  have hπ := isOpenMap_monicPolynomialRootProjection p
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := 𝔸) b))
  have hpt : (fun i : Fin n => y (algebraMap 𝔸 B (MvPolynomial.X i))) =
      (toMinpolyRootLocus (n := n) b y).val.1 :=
    _root_.funext fun i => (toMinpolyRootLocus_fst b y i).symm
  show _ ∈ nhds (fun i : Fin n => y (algebraMap 𝔸 B (MvPolynomial.X i)))
  rw [hpt]
  apply Filter.mem_of_superset ((hπ V hV).mem_nhds ⟨_, hyV, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨z, rfl⟩ := hms v
  have hz : z ∈ U := by
    by_contra hn
    exact hv ⟨z, hn, rfl⟩
  exact ⟨z, hz, (_root_.funext (toMinpolyRootLocus_fst b z)).symm⟩

end Langlands.AlgebraicGeometry.PointTopology.AlgPoint
