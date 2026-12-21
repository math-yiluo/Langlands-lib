import Langlands.GroupScheme.Lie.DualCommutator
import Langlands.GroupScheme.TwistedFixedLift
import Langlands.GroupScheme.Torus.ActionWeightDecomposition
import Langlands.GroupScheme.Torus.DiagonalizableAveraging
import Langlands.GroupScheme.Rational.KernelCentralizerTangent
import Langlands.GroupScheme.Lie.SubgroupTangent

/-! # Invariant lifts of brackets for diagonalizable actions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
namespace Langlands.GroupScheme

open Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
  {A : Type u} [CommRing A] [Algebra R A]

namespace AutomorphicAction

private theorem affineMap_dualLift_differential (a : AutomorphicAction H G)
    {B : Type u} [CommRing B] [Algebra R B] (incl : A →ₐ[R] B) (s : B) (hs : s * s = 0)
    (h : AffinePoints H A) (x : Additive (lieKernel G A)) :
    affineMap G (dualLift R incl s hs) (a.differential h x).toMul.val =
      a.act (affineMap H incl h) (affineMap G (dualLift R incl s hs) x.toMul.val) := by
  have e : (dualLift R incl s hs).comp (TrivSqZeroExt.inlAlgHom R A A) = incl := by
    ext b
    simp [dualLift]
  rw [differential_val, affineAct_naturality, constant, ← affineMap_comp, e]

private theorem differential_lie_of_dualLift (a : AutomorphicAction H G)
    (h : AffinePoints H A) (x y : Additive (lieKernel G A))
    {B : Type u} [CommRing B] [Algebra R B] (incl : A →ₐ[R] B) (δ ε : B)
    (hδ : δ * δ = 0) (hε : ε * ε = 0) (hεδ : ε * δ * (ε * δ) = 0)
    (hinj : Function.Injective (dualLift R incl (ε * δ) hεδ)) :
    a.differential h ⁅x, y⁆ = ⁅a.differential h x, a.differential h y⁆ := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply TwistedFixed.affineMap_injective (H := G) (A := DualNumber A)
    (B := B) (dualLift R incl (ε * δ) hεδ) hinj
  have hc (u v : Additive (lieKernel G A)) :
      (affineMap G (dualLift R incl δ hδ) v.toMul.val)⁻¹ *
          affineMap G (dualLift R incl ε hε) u.toMul.val *
          affineMap G (dualLift R incl δ hδ) v.toMul.val *
          (affineMap G (dualLift R incl ε hε) u.toMul.val)⁻¹ =
        affineMap G (dualLift R incl (ε * δ) hεδ) (⁅u, v⁆ : Additive (lieKernel G A)).toMul.val :=
    commutator_dualLift G incl δ ε hδ hε hεδ v.toMul u.toMul
  rw [affineMap_dualLift_differential, ← hc x y, ← hc (a.differential h x) (a.differential h y)]
  simp only [affineMap_dualLift_differential, act_mul_right, act_inv]

private theorem differential_lie_of_direction (a : AutomorphicAction H G)
    (h : AffinePoints H A) (x y : Additive (lieKernel G A))
    {B : Type u} [CommRing B] [Algebra R B] (i : A →ₐ[R] B) (d : B)
    (hd : d * d = 0) (hi : Function.Injective i)
    (hdi : Function.Injective (fun b => d * i b)) :
    a.differential h ⁅x, y⁆ = ⁅a.differential h x, a.differential h y⁆ := by
  let incl : A →ₐ[R] DualNumber B := (TrivSqZeroExt.inlAlgHom R B B).comp i
  let δ : DualNumber B := TrivSqZeroExt.inl d
  let ε : DualNumber B := TrivSqZeroExt.inr 1
  have hδ : δ * δ = 0 := by
    change (TrivSqZeroExt.inlAlgHom R B B) d * (TrivSqZeroExt.inlAlgHom R B B) d = 0
    rw [← map_mul, hd, map_zero]
  have hε : ε * ε = 0 := by simp [ε]
  have hεδ : ε * δ * (ε * δ) = 0 :=
    (mul_mul_mul_comm ε δ ε δ).trans (by rw [hε, zero_mul])
  have hinj : Function.Injective (dualLift R incl (ε * δ) hεδ) := by
    intro b c hbc
    have hfst := congrArg (fun z : DualNumber B => z.fst) hbc
    have hsnd := congrArg (fun z : DualNumber B => z.snd) hbc
    simp [dualLift, DualNumber.lift_apply_apply, incl, ε, δ, mul_comm _ d] at hfst hsnd
    exact TrivSqZeroExt.ext (hi hfst) (hdi hsnd)
  exact differential_lie_of_dualLift a h x y (B := DualNumber B)
    incl δ ε hδ hε hεδ hinj

/-- An automorphism of the group acts on the tangent space by a Lie automorphism. -/
theorem differential_lie (a : AutomorphicAction H G)
    (h : AffinePoints H A) (x y : Additive (lieKernel G A)) :
    a.differential h ⁅x, y⁆ = ⁅a.differential h x, a.differential h y⁆ := by
  refine differential_lie_of_direction a h x y (B := DualNumber A)
    (TrivSqZeroExt.inlAlgHom R A A) DualNumber.eps DualNumber.eps_mul_eps ?_ ?_
  · intro b c e
    exact congrArg (fun z : DualNumber A => z.fst) e
  · intro b c e
    simpa using congrArg (fun z : DualNumber A => z.snd) e

end AutomorphicAction

namespace Diagonalizable.Averaging

attribute [local instance] Lie.coordinateOriginAlgebra

variable {Λ : Type u} [AddCommGroup Λ]
  (a : AutomorphicAction (groupScheme R Λ).toGrp G)

/-- Apply the universal element of the acting group to a constant tangent vector. -/
def orbitVector (z : Additive (lieKernel G R)) :
    Additive (lieKernel G (AddMonoidAlgebra R Λ)) :=
  a.differential (universalPoint R Λ) (lieKernelMapLinear G (Algebra.ofId R _) z)

/-- Projection of a tangent vector onto degree zero. -/
def invariantPart (z : Additive (lieKernel G R)) : Additive (lieKernel G R) :=
  kernelCoefficient G R Λ 0 (orbitVector a z)

private theorem orbitVector_map (z : Additive (lieKernel G R))
    (f : AddMonoidAlgebra R Λ →ₐ[R] A) :
    lieKernelMapLinear G f (orbitVector a z) =
      a.differential (affineMap _ f (universalPoint R Λ))
        (lieKernelMapLinear G (Algebra.ofId R A) z) := by
  rw [orbitVector, a.differential_naturality]
  congr 1
  apply (kernelDerivationLinearEquiv G).injective
  apply Derivation.ext
  intro c
  simp only [kernelDerivationLinearEquiv_map, Algebra.ofId_apply, AlgHom.commutes]

private theorem kernelCoefficient_translation (r : Multiplicative Λ →* Aˣ)
    (w : Additive (lieKernel G (AddMonoidAlgebra A Λ))) :
    kernelCoefficient G A Λ 0
      (lieKernelMapLinear G ((translation Λ r).restrictScalars R) w) =
      kernelCoefficient G A Λ 0 w := by
  apply (kernelDerivationLinearEquiv G).injective
  apply Derivation.ext
  intro c
  rw [kernelCoefficient_apply, kernelDerivationLinearEquiv_map, kernelCoefficient_apply]
  exact coeff_zero_translation Λ r _

private theorem kernelMap_comp {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (f : A →ₐ[R] B) (g : B →ₐ[R] C)
    (w : Additive (lieKernel G A)) :
    lieKernelMapLinear G g (lieKernelMapLinear G f w) =
      lieKernelMapLinear G (g.comp f) w := by
  apply (kernelDerivationLinearEquiv G).injective
  apply Derivation.ext
  intro c
  simp only [kernelDerivationLinearEquiv_map, AlgHom.comp_apply]

variable [LocallyOfFiniteType G.X.hom]

theorem differential_invariantPart (z : Additive (lieKernel G R))
    (h : AffinePoints (groupScheme R Λ).toGrp A) :
    a.differential h (lieKernelMapLinear G (Algebra.ofId R A) (invariantPart a z)) =
      lieKernelMapLinear G (Algebra.ofId R A) (invariantPart a z) := by
  let t := (translation Λ (pointsEquiv R Λ A h)).restrictScalars R
  have ht : lieKernelMapLinear G t (lieKernelMapLinear G (scalars R Λ A) (orbitVector a z)) =
      a.differential (affineMap _ (const R Λ A) h)
        (lieKernelMapLinear G (scalars R Λ A) (orbitVector a z)) := by
    rw [kernelMap_comp, orbitVector_map, orbitVector_map, affineMap_comp]
    change a.differential (affineMap _ t (point R Λ A)) _ = _
    rw [translation_point]
    change a.differentialRepresentation (AddMonoidAlgebra A Λ) (_ * _) _ = _
    rw [map_mul]
    rfl
  rw [invariantPart, ← kernelCoefficient_map, ← kernelCoefficient_differential,
    ← ht, kernelCoefficient_translation]

theorem invariantPart_mem_range {C : GroupScheme (Spec R)} [IsAffineHom C.X.hom]
    (j : C ⟶ G) (hj : a.fixedSubgroup.IsRepresentedBy j)
    (z : Additive (lieKernel G R)) :
    invariantPart a z ∈ LinearMap.range (targetMapLinear j R) := by
  rw [← a.fixedSubgroup.lie_eq_range R j hj]
  apply (a.isFixed_iff_mem_lieInvariants _).mpr
  intro B _ _ b
  exact differential_invariantPart a z b

omit [LocallyOfFiniteType G.X.hom] in
private theorem kernelCoefficient_zero_const (x : Additive (lieKernel G R)) :
    kernelCoefficient G R Λ 0
      (lieKernelMapLinear G (Algebra.ofId R (AddMonoidAlgebra R Λ)) x) = x := by
  have h := kernelCoefficient_monomial G (0 : Λ) 0 (1 : R) x
  rw [show AddMonoidAlgebra.single (0 : Λ) (1 : R) = 1 from rfl, one_smul] at h
  have eq : Algebra.ofId R (AddMonoidAlgebra R Λ) =
      IsScalarTower.toAlgHom R R (AddMonoidAlgebra R Λ) :=
    AlgHom.ext fun b => rfl
  rw [eq]
  simpa using h

/-- The projection fixes precisely the Lie algebra of the represented fixed subgroup. -/
theorem invariantPart_eq_self_iff {C : GroupScheme (Spec R)} [IsAffineHom C.X.hom]
    (j : C ⟶ G) (hj : a.fixedSubgroup.IsRepresentedBy j)
    (z : Additive (lieKernel G R)) :
    invariantPart a z = z ↔ z ∈ LinearMap.range (targetMapLinear j R) := by
  constructor
  · intro e
    exact e ▸ invariantPart_mem_range a j hj z
  · intro hz
    rw [← a.fixedSubgroup.lie_eq_range R j hj] at hz
    have h := (a.isFixed_iff_mem_lieInvariants z).mp hz
    rw [invariantPart, orbitVector, h _ (universalPoint R Λ)]
    exact kernelCoefficient_zero_const _

theorem invariantPart_idempotent (z : Additive (lieKernel G R)) :
    invariantPart a (invariantPart a z) = invariantPart a z := by
  change kernelCoefficient G R Λ 0 (orbitVector a (invariantPart a z)) = _
  rw [orbitVector, differential_invariantPart]
  exact kernelCoefficient_zero_const _

private theorem kernelCoefficient_lie_const
    (v : Additive (lieKernel G (AddMonoidAlgebra A Λ))) (x : Additive (lieKernel G A)) :
    kernelCoefficient G A Λ 0
      ⁅v, lieKernelMapLinear G (IsScalarTower.toAlgHom R A (AddMonoidAlgebra A Λ)) x⁆ =
      ⁅kernelCoefficient G A Λ 0 v, x⁆ := by
  classical
  have hsum (p : Λ →₀ Additive (lieKernel G A)) :
      kernelCoefficient G A Λ 0
        ⁅p.sum (fun n y => AddMonoidAlgebra.single n (1 : A) •
          lieKernelMapLinear G (IsScalarTower.toAlgHom R A (AddMonoidAlgebra A Λ)) y),
          lieKernelMapLinear G (IsScalarTower.toAlgHom R A (AddMonoidAlgebra A Λ)) x⁆ =
        ⁅p 0, x⁆ := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq =>
        rw [Finsupp.sum_add_index]
        · simp only [add_lie, map_add, hp, hq, Finsupp.add_apply]
        · intro n _; rw [map_zero, smul_zero]
        · intro n _ y z; rw [map_add, smul_add]
    | single n y =>
        rw [Finsupp.sum_single_index (by rw [map_zero, smul_zero]), smul_lie,
          ← lieKernelMapLinear_lie, kernelCoefficient_monomial]
        by_cases hn : n = 0
        · subst n; simp
        · simp [hn, Ne.symm hn]
  simpa only [kernelCoefficients_reconstruct, kernelCoefficients_apply] using
    hsum (kernelCoefficients G v)

/-- If the input and the output have the same grade, averaging any bracket lift
still gives a lift. -/
theorem invariantPart_lie {χ : characterLattice (groupScheme R Λ)}
    {x y z : Additive (lieKernel G R)}
    (hx : x ∈ a.lieWeightSpace (𝟙 _) χ) (hy : y ∈ a.lieWeightSpace (𝟙 _) χ)
    (hz : ⁅z, x⁆ = y) : ⁅invariantPart a z, x⁆ = y := by
  let D := AddMonoidAlgebra R Λ
  let t := universalPoint R Λ
  have eig (w : Additive (lieKernel G R)) (hw : w ∈ a.lieWeightSpace (𝟙 _) χ) :
      a.differential t (lieKernelMapLinear G (Algebra.ofId R D) w) =
        (characterValue χ t : D) • lieKernelMapLinear G (Algebra.ofId R D) w := by
    simpa using hw D t
  have he := congrArg (fun w => a.differential t
    (lieKernelMapLinear G (Algebra.ofId R D) w)) hz
  rw [lieKernelMapLinear_lie, a.differential_lie, eig x hx, eig y hy, lie_smul] at he
  have he' : ⁅orbitVector a z, lieKernelMapLinear G (Algebra.ofId R D) x⁆ =
      lieKernelMapLinear G (Algebra.ofId R D) y :=
    (characterValue χ t).isUnit.smul_left_cancel.mp he
  rw [invariantPart, ← kernelCoefficient_lie_const]
  change kernelCoefficient G R Λ 0 ⁅orbitVector a z, lieKernelMapLinear G (Algebra.ofId R D) x⁆ = _
  rw [he']
  exact kernelCoefficient_zero_const _

end Diagonalizable.Averaging

end Langlands.GroupScheme
