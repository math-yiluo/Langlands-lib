import Langlands.Endoscopy.Weighted.CommutingJet
import Langlands.Endoscopy.Weighted.ScalarParameter

/-! # Uniform integral estimates for linear maps on toral parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open Nonstandard LocalField ValuativeRel CommutingPerturbation PrimeDescent
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {D : BasedDatum}

section Linear
variable {k : Type u} [Field k] (v : AddValuation k (WithTop ℝ))

private theorem integral_mul_of_deep (a : k) :
    ∃ N : ℕ, ∀ z : k, ((N : ℝ) : WithTop ℝ) ≤ v z → 0 ≤ v (z * a) := by
  by_cases ha : a = 0
  · exact ⟨0, fun z _ => by rw [ha, mul_zero, AddValuation.map_zero]; exact le_top⟩
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ha)
  obtain ⟨N, hN⟩ := exists_nat_gt (-r)
  refine ⟨N, fun z hz => ?_⟩
  rw [AddValuation.map_mul, ← hr]
  refine le_trans ?_ (add_le_add_left hz _)
  rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
  linarith

private theorem point_expansion {I : Type*} [Fintype I] (b : Module.Basis I ℤ D.X)
    (X : ToralPoint D k) :
    X = ∑ i, X (b i) • ((Algebra.linearMap ℤ k).comp (b.coord i)) := by
  classical
  apply b.ext
  intro j
  simp [LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- For any fixed linear map into a finite coordinate space, sufficiently
deep toral values give integral coordinates. -/
theorem toral_integral_bound {d : ℕ} (f : ToralPoint D k →ₗ[k] (Fin d → k)) :
    ∃ N : ℕ, ∀ X : ToralPoint D k, (∀ χ, ((N : ℝ) : WithTop ℝ) ≤ v (X χ)) →
      ∀ a, 0 ≤ v (f X a) := by
  let b := Module.finBasis ℤ D.X
  let t (i) : ToralPoint D k := (Algebra.linearMap ℤ k).comp (b.coord i)
  choose n hn using fun i a => integral_mul_of_deep v (f (t i) a)
  let N := Finset.univ.sup fun i => Finset.univ.sup (n i)
  refine ⟨N, fun X hX a => ?_⟩
  rw [point_expansion b X, map_sum, Finset.sum_apply]
  apply v.map_le_sum
  intro i hi
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  apply hn i a
  refine le_trans ?_ (hX (b i))
  have h : n i a ≤ N := le_trans (Finset.le_sup (f := n i) (Finset.mem_univ a))
    (Finset.le_sup (f := fun i => Finset.univ.sup (n i)) hi)
  exact WithTop.coe_le_coe.mpr (Nat.cast_le.mpr h)

end Linear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]

local notation "Ω" => SeparableClosure F

/-- A lower bound on the valuation of every character value. -/
def ToralJet (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (N : ℕ) (Z : ToralPoint D (SeparableClosure F)) : Prop :=
  ∀ χ, ((N : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F (SeparableClosure F) (Z χ)

private theorem integral_of_geometric (a : F)
    (h : 0 ≤ algebraicExtensionAddValuation F Ω (algebraMap F Ω a)) : a ≤ᵥ 1 := by
  apply (ValuativeRel.valuation F).vle_one_iff.mpr
  change a ∈ 𝒪[F]
  rw [← FML.ord_nonneg_iff_mem_integer]
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr ha)
  rw [algebraicExtensionAddValuation_base_of_ord_eq F Ω hn.symm, ← WithTop.coe_zero,
    WithTop.coe_le_coe] at h
  rw [← hn, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact_mod_cast h

namespace PrimeDescent.UnramifiedStage
variable (P : UnramifiedStage F)
    [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
local notation "L" => SeparableClosure P.K

theorem integral_of_lower {d : ℕ} (c : FiniteCoordinates G d)
    (y : Additive (lieKernel G P.K)) (z : Additive (lieKernel G Ω))
    (hy : lieKernelMapLinear G (IsScalarTower.toAlgHom F P.K L) y =
      lieKernelMapLinear G P.closureEquiv.toAlgHom z)
    (hz : ∀ a, 0 ≤ algebraicExtensionAddValuation F Ω (c.equiv (CommAlgCat.of F Ω) z a)) :
    IntegralCoordinates c y := by
  have h₁ : c.equiv (CommAlgCat.of F L)
      (lieKernelMapLinear G (IsScalarTower.toAlgHom F P.K L) y) =
      fun a => algebraMap P.K L (c.equiv (CommAlgCat.of F P.K) y a) :=
    c.naturality (CommAlgCat.ofHom (IsScalarTower.toAlgHom F P.K L)) y
  have h₂ : c.equiv (CommAlgCat.of F L)
      (lieKernelMapLinear G P.closureEquiv.toAlgHom z) =
      fun a => P.values (c.equiv (CommAlgCat.of F Ω) z a) :=
    c.naturality (CommAlgCat.ofHom P.closureEquiv.toAlgHom) z
  intro a
  have he := congrFun (h₁.symm.trans ((congrArg (c.equiv (CommAlgCat.of F L)) hy).trans h₂)) a
  exact integral_of_geometric (c.equiv (CommAlgCat.of F P.K) y a)
    ((P.integral_value _).mpr (hz a) |>.trans_eq
      (congrArg (algebraicExtensionAddValuation P.K L) he.symm))

end PrimeDescent.UnramifiedStage

namespace LocalModel
variable [LocallyOfFiniteType G.X.hom]

attribute [local instance] modelAffine

/-- The bound for a fixed linear map into the Lie algebra holds in every
extended lattice whenever the geometric vector descends. -/
theorem toral_lattice_bound (B : IntegralModel ↥𝒪[F] F G) (hB : B.IsSmooth)
    (f : ToralPoint D Ω →ₗ[Ω] Additive (lieKernel G Ω)) :
    ∃ N : ℕ, ∀ (P : UnramifiedStage F) [Algebra F (SeparableClosure P.K)]
      [IsScalarTower F P.K (SeparableClosure P.K)]
      [Algebra ↥𝒪[F] ↥𝒪[P.K]] [Algebra ↥𝒪[F] P.K]
      [IsScalarTower ↥𝒪[F] ↥𝒪[P.K] P.K] [IsScalarTower ↥𝒪[F] F P.K],
      ∀ (Z : ToralPoint D Ω), ToralJet F N Z → ∀ y : Additive (lieKernel G P.K),
      lieKernelMapLinear G (IsScalarTower.toAlgHom F P.K (SeparableClosure P.K)) y =
        lieKernelMapLinear G P.closureEquiv.toAlgHom (f Z) →
      (kernelBaseChangeLinearEquiv F P.K G P.K).symm y ∈
        RationalLie.lattice (B.baseChange ↥𝒪[P.K] P.K) := by
  obtain ⟨d, b, hb⟩ := UnipotentHaar.exists_basis_lattice B hB
  let c := finiteCoordinatesOfBasis G b
  obtain ⟨N, hN⟩ := toral_integral_bound (algebraicExtensionAddValuation F Ω)
    ((c.equiv (CommAlgCat.of F Ω)).toLinearMap.comp f)
  refine ⟨N, ?_⟩
  intro P _ _ _ _ _ _ Z hZ y hy
  apply (lattice_baseChange_iff P.K b B hB hb _).mpr
  exact (congrArg (IntegralCoordinates c)
    ((kernelBaseChangeLinearEquiv F P.K G P.K).apply_symm_apply y)).mpr
    (P.integral_of_lower c y (f Z) hy (hN Z hZ))

end LocalModel
end Langlands.Endoscopy.Weighted
