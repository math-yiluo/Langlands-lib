import Langlands.AlgebraicGeometry.PointTopology.ComplexMonicPointProjection
import Langlands.AlgebraicGeometry.PointTopology.GenericMonicModel
import Langlands.Analysis.ConnectedComplexRootLocus
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Topology.LocalAtTarget

/-! # Connectedness of complex points of integral affine schemes -/

noncomputable section

open Function Polynomial Set
open Langlands.Analysis

namespace Langlands.AlgebraicGeometry.PointTopology.AlgPoint

variable {n : ℕ}

set_option hygiene false in
local notation "𝔸" => MvPolynomial (Fin n) ℂ

local instance : IsIntegrallyClosed 𝔸 := UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
variable [Algebra 𝔸 B] [IsScalarTower ℂ 𝔸 B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B]

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
private theorem restrict_point_eq_eval (b : B) (y : AlgPoint ℂ B ℂ) :
    y.toAlgHom.toRingHom.comp (algebraMap 𝔸 B) =
      MvPolynomial.eval (toMinpolyRootLocus (n := n) b y).val.1 := by
  have h : y.toAlgHom.comp (IsScalarTower.toAlgHom ℂ 𝔸 B) =
      MvPolynomial.aeval (toMinpolyRootLocus (n := n) b y).val.1 := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, toMinpolyRootLocus_fst]
    rfl
  exact congrArg AlgHom.toRingHom h

omit [IsDomain B] [FaithfulSMul 𝔸 B] [Module.Finite 𝔸 B] in
private theorem eq_of_minpolyRootLocus_eq (b : B) (d : 𝔸)
    (hd : ∀ x : B, d • x ∈ Algebra.adjoin 𝔸 ({b} : Set B))
    (y z : AlgPoint ℂ B ℂ)
    (h : toMinpolyRootLocus (n := n) b y = toMinpolyRootLocus (n := n) b z)
    (hdy : d.eval (toMinpolyRootLocus (n := n) b y).val.1 ≠ 0) : y = z := by
  have hbase : y.toAlgHom.toRingHom.comp (algebraMap 𝔸 B) =
      z.toAlgHom.toRingHom.comp (algebraMap 𝔸 B) := by
    rw [restrict_point_eq_eval b y, restrict_point_eq_eval b z, h]
  have hb : y b = z b := by
    simpa only [toMinpolyRootLocus_snd] using congrArg (fun t => t.val.2) h
  have hdy' : y (algebraMap 𝔸 B d) ≠ 0 := by
    change (y.toAlgHom.toRingHom.comp (algebraMap 𝔸 B)) d ≠ 0
    rwa [restrict_point_eq_eval b y]
  have hdz : y (algebraMap 𝔸 B d) = z (algebraMap 𝔸 B d) :=
    congrArg (fun f => f d) hbase
  apply AlgPoint.ext
  intro x
  apply mul_left_cancel₀ hdy'
  have he := hd x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨q, hq⟩ := he
  have hq' : Polynomial.eval₂ (algebraMap 𝔸 B) b q = algebraMap 𝔸 B d * x := by
    rw [← Algebra.smul_def]
    exact hq
  have key : y.toAlgHom.toRingHom (algebraMap 𝔸 B d * x) =
      z.toAlgHom.toRingHom (algebraMap 𝔸 B d * x) := by
    rw [← hq', Polynomial.hom_eval₂, Polynomial.hom_eval₂, hbase]
    exact congrArg (fun t => Polynomial.eval₂ (z.toAlgHom.toRingHom.comp (algebraMap 𝔸 B)) t q) hb
  rw [map_mul, map_mul] at key
  change y.toAlgHom.toRingHom _ * y.toAlgHom.toRingHom _ =
    y.toAlgHom.toRingHom _ * z.toAlgHom.toRingHom _
  rw [key]
  exact congrArg (· * z.toAlgHom.toRingHom x) hdz.symm

include n in
private theorem connectedSpace_of_finitePolynomial : ConnectedSpace (AlgPoint ℂ B ℂ) := by
  obtain ⟨b, d, hd, hgen⟩ := exists_generator_and_multiplier (A := 𝔸) (B := B)
  let p := minpoly 𝔸 b
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := 𝔸) b)
  have hi : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := 𝔸) b)
  obtain ⟨g, hg, hsep⟩ := exists_separable_specialization_open p hp hi
  let D := d * g
  have hD₀ : D ≠ 0 := mul_ne_zero hd hg
  have hD : ∃ t : Fin n → ℂ, D.eval t ≠ 0 := by
    by_contra! h
    exact hD₀ (MvPolynomial.funext fun t => (h t).trans (map_zero _).symm)
  have hs (t : Fin n → ℂ) (ht : D.eval t ≠ 0) :
      (specializeComplexPolynomial p t).Separable := by
    exact hsep (MvPolynomial.eval t) (fun h => ht (by simp [D, h]))
  let T := {v : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial p v.1).IsRoot v.2}
  let W : Set T := {v | D.eval v.val.1 ≠ 0}
  let m : AlgPoint ℂ B ℂ → T := toMinpolyRootLocus (n := n) b
  obtain ⟨hc, hsurj⟩ := toMinpolyRootLocus_closed_surjective (n := n) b
  let S := m ⁻¹' W
  have hinj : Injective (W.restrictPreimage m) := by
    intro y z h
    apply Subtype.ext
    refine eq_of_minpolyRootLocus_eq b d hgen y.val z.val (congrArg Subtype.val h) ?_
    intro he
    apply y.property
    simp only [D, map_mul]
    exact mul_eq_zero_of_left he _
  let e : S ≃ₜ W :=
    Equiv.toHomeomorphOfContinuousClosed
      (Equiv.ofBijective (W.restrictPreimage m) ⟨hinj, W.restrictPreimage_surjective hsurj⟩)
      ((continuous_toMinpolyRootLocus b).restrictPreimage) (hc.restrictPreimage W)
  let e' : W ≃ₜ ComplexRootLocus p D :=
    { toFun := fun v => ⟨v.val.val, v.property, v.val.property⟩
      invFun := fun v => ⟨⟨v.val, v.property.2⟩, v.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hconn : ConnectedSpace S :=
    (e.trans e').connectedSpace_iff.mpr (connectedSpace_complexRootLocus p D hp hi hD hs)
  have hdense : Dense S := by
    have he : S = (fun y : AlgPoint ℂ B ℂ => fun i : Fin n =>
        y (algebraMap 𝔸 B (MvPolynomial.X i))) ⁻¹' {x | D.eval x ≠ 0} := by
      ext y
      change D.eval (m y).val.1 ≠ 0 ↔ _
      rw [_root_.funext (toMinpolyRootLocus_fst b y)]
      rfl
    rw [he]
    exact (dense_polynomialNonvanishing D hD).preimage isOpenMap_finiteAffineProjection
  rw [connectedSpace_iff_univ, ← hdense.closure_eq]
  exact (isConnected_iff_connectedSpace.mpr hconn).closure

variable (B) in
/-- The complex points of a finitely generated complex domain are connected
in the affine evaluation topology. -/
theorem connectedSpace_of_complexDomain [Algebra.FiniteType ℂ B] :
    ConnectedSpace (AlgPoint ℂ B ℂ) := by
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  let _ : Algebra (MvPolynomial (Fin n) ℂ) B := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.Finite (MvPolynomial (Fin n) ℂ) B := hfin
  have : FaithfulSMul (MvPolynomial (Fin n) ℂ) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  exact connectedSpace_of_finitePolynomial (n := n)

end Langlands.AlgebraicGeometry.PointTopology.AlgPoint
