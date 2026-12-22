import Langlands.Endoscopy.Weighted.GradeBracketAveraging
import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.Algebra.BoundedNilpotentTriple

/-! # Projection to a grade and the bracket equations of a graded triple -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
namespace Langlands.GroupScheme

open Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
  {A : Type u} [CommRing A] [Algebra R A]

namespace Diagonalizable.Averaging

attribute [local instance] Lie.coordinateOriginAlgebra

variable {Λ : Type u} [AddCommGroup Λ]
  (a : AutomorphicAction (groupScheme R Λ).toGrp G)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The coefficient of degree `n` in the universal orbit vector. -/
def part (n : Λ) (z : Additive (lieKernel G R)) : Additive (lieKernel G R) :=
  kernelCoefficient G R Λ n (orbitVector a z)

private theorem eval_character_value (n : Λ) (h : AffinePoints (groupScheme R Λ).toGrp A) :
    characterValue (DiagonalizableCharacter.evalCharacter R Λ n) h =
      pointsEquiv R Λ A h (.ofAdd n) := by
  apply Units.ext
  rw [characterValue, Gm.affinePointsEquiv_val, DiagonalizableCharacter.evalCharacter_apply]
  have he := Corepresented.map_affineSectionsIso_pointsEquiv (functor R Λ)
    (grpCorepresentation R Λ) (CommAlgCat.of R A) h
  refine Eq.trans ?_ (congrArg (fun y : Multiplicative Λ →* Aˣ => (y (.ofAdd n) : A)) he)
  exact RingHom.congr_fun (Corepresented.affineSectionsIso_hom_ringHom (CommAlgCat.of R A)).symm
    (characterPointsEquiv R Λ _ h (.ofAdd n)).val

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

private theorem kernelCoefficient_translation (n : Λ) (r : Multiplicative Λ →* Aˣ)
    (w : Additive (lieKernel G (AddMonoidAlgebra A Λ))) :
    kernelCoefficient G A Λ n
      (lieKernelMapLinear G ((translation Λ r).restrictScalars R) w) =
      (r (.ofAdd n) : A) • kernelCoefficient G A Λ n w := by
  apply (kernelDerivationLinearEquiv G).injective
  apply Derivation.ext
  intro c
  rw [kernelCoefficient_apply, kernelDerivationLinearEquiv_map, map_smul, Derivation.smul_apply,
    kernelCoefficient_apply, smul_eq_mul, mul_comm]
  exact coeff_translation Λ r _ n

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

theorem differential_part (n : Λ) (z : Additive (lieKernel G R))
    (h : AffinePoints (groupScheme R Λ).toGrp A) :
    a.differential h (lieKernelMapLinear G (Algebra.ofId R A) (part a n z)) =
      (pointsEquiv R Λ A h (.ofAdd n) : A) •
        lieKernelMapLinear G (Algebra.ofId R A) (part a n z) := by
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
  rw [part, ← kernelCoefficient_map, ← kernelCoefficient_differential,
    ← ht, kernelCoefficient_translation]

theorem part_mem (n : Λ) (z : Additive (lieKernel G R)) :
    part a n z ∈ a.lieWeightSpace (𝟙 _) (DiagonalizableCharacter.evalCharacter R Λ n) := by
  intro B _ _ b
  simpa [eval_character_value] using differential_part a n z b

private theorem kernelCoefficient_lie_const (b : Λ)
    (v : Additive (lieKernel G (AddMonoidAlgebra A Λ))) (x : Additive (lieKernel G A)) :
    kernelCoefficient G A Λ b
      ⁅v, lieKernelMapLinear G (IsScalarTower.toAlgHom R A (AddMonoidAlgebra A Λ)) x⁆ =
      ⁅kernelCoefficient G A Λ b v, x⁆ := by
  classical
  have hsum (p : Λ →₀ Additive (lieKernel G A)) :
      kernelCoefficient G A Λ b
        ⁅p.sum (fun n y => AddMonoidAlgebra.single n (1 : A) •
          lieKernelMapLinear G (IsScalarTower.toAlgHom R A (AddMonoidAlgebra A Λ)) y),
          lieKernelMapLinear G (IsScalarTower.toAlgHom R A (AddMonoidAlgebra A Λ)) x⁆ =
        ⁅p b, x⁆ := by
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
        by_cases hn : n = b
        · subst n; simp
        · simp [hn, Ne.symm hn]
  simpa only [kernelCoefficients_reconstruct, kernelCoefficients_apply] using
    hsum (kernelCoefficients G v)

omit [LocallyOfFiniteType G.X.hom] in
private theorem coeff_shift (r n : Λ) (v : Additive (lieKernel G (AddMonoidAlgebra R Λ))) :
    kernelCoefficient G R Λ (r+n) (AddMonoidAlgebra.single r (1 : R) • v) =
      kernelCoefficient G R Λ n v := by
  apply (kernelDerivationLinearEquiv G).injective
  apply Derivation.ext
  intro c
  rw [kernelCoefficient_apply, map_smul, kernelCoefficient_apply]
  change (AddMonoidAlgebra.single r (1 : R) * (kernelDerivationLinearEquiv G v c)).coeff (r+n) = _
  rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul]

omit [LocallyOfFiniteType G.X.hom] in
private theorem orbit_of_mem {r : Λ} {x : Additive (lieKernel G R)}
    (hx : x ∈ a.lieWeightSpace (𝟙 _) (DiagonalizableCharacter.evalCharacter R Λ r)) :
    orbitVector a x = AddMonoidAlgebra.single r (1 : R) •
        lieKernelMapLinear G (Algebra.ofId R (AddMonoidAlgebra R Λ)) x := by
  have h := hx (AddMonoidAlgebra R Λ) (universalPoint R Λ)
  rw [eval_character_value, pointsEquiv_universalPoint] at h
  simpa [orbitVector] using h

omit [LocallyOfFiniteType G.X.hom] in
theorem part_self {r : Λ} {x : Additive (lieKernel G R)}
    (hx : x ∈ a.lieWeightSpace (𝟙 _) (DiagonalizableCharacter.evalCharacter R Λ r)) :
    part a r x = x := by
  rw [part, orbit_of_mem a hx]
  have eq : Algebra.ofId R (AddMonoidAlgebra R Λ) =
      IsScalarTower.toAlgHom R R (AddMonoidAlgebra R Λ) := AlgHom.ext fun b => rfl
  rw [eq, kernelCoefficient_monomial]
  simp

theorem part_lie {r : Λ} {x : Additive (lieKernel G R)}
    (hx : x ∈ a.lieWeightSpace (𝟙 _) (DiagonalizableCharacter.evalCharacter R Λ r))
    (n : Λ) (y : Additive (lieKernel G R)) :
    part a (r+n) ⁅y,x⁆ = ⁅part a n y, x⁆ := by
  have he : orbitVector a ⁅y,x⁆ = ⁅orbitVector a y, orbitVector a x⁆ := by
    rw [orbitVector, lieKernelMapLinear_lie, a.differential_lie]; rfl
  rw [part, he, orbit_of_mem a hx, lie_smul, coeff_shift, part]
  have eq : Algebra.ofId R (AddMonoidAlgebra R Λ) =
      IsScalarTower.toAlgHom R R (AddMonoidAlgebra R Λ) := AlgHom.ext fun b => rfl
  rw [eq, kernelCoefficient_lie_const]

set_option synthInstance.maxHeartbeats 150000

omit [LocallyOfFiniteType G.X.hom] in
theorem part_neg (n : Λ) (y : Additive (lieKernel G R)) : part a n (-y) = -part a n y := by
  simp only [part, orbitVector, map_neg]

omit [LocallyOfFiniteType G.X.hom] in
theorem part_add (n : Λ) (y z : Additive (lieKernel G R)) :
    part a n (y + z) = part a n y + part a n z := by
  simp only [part, orbitVector, map_add]

theorem part_lie_left {r : Λ} {x : Additive (lieKernel G R)}
    (hx : x ∈ a.lieWeightSpace (𝟙 _) (DiagonalizableCharacter.evalCharacter R Λ r))
    (n : Λ) (y : Additive (lieKernel G R)) :
    part a (r+n) ⁅x,y⁆ = ⁅x,part a n y⁆ := by
  rw [← lie_skew x y, part_neg, part_lie a hx, lie_skew]

end Diagonalizable.Averaging
end Langlands.GroupScheme

open Langlands.GroupScheme Langlands.GroupScheme.Diagonalizable.Averaging
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The graded triple follows from an ambient double-bracket equation and a bound
on the nilpotence exponent of the adjoint operator. -/
theorem gradedTriple_of_ad_sq_range {m : ℕ} [NeZero m]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G) (r : ZMod m)
    {X : Additive (lieKernel G k)} (hx : X ∈ grade a r) (hne : X ≠ 0)
    {n : ℕ} (hA : LieAlgebra.ad k _ X ^ n = 0) (hp : n + 1 < ringChar k)
    (hr : X ∈ (LieAlgebra.ad k _ X ^ 2).range) :
    ∃ H ∈ grade a 0, ∃ Y ∈ grade a (-r), IsSl2Triple H X Y := by
  let A := LieAlgebra.ad k _ X
  let s : ULift.{u} (ZMod m) := ULift.up r
  unfold grade at hx
  obtain ⟨z, hz⟩ := hr
  let f := (-2 : k) • z
  let h := ⁅X,f⁆
  have he : ⁅h,X⁆ = (2 : k) • X := by
    have h' : ⁅X,h⁆ = (-2 : k) • X := by
      change A (A ((-2 : k) • z)) = _
      rw [map_smul, map_smul, ← Module.End.mul_apply, ← pow_two]
      exact congrArg ((-2 : k) • ·) hz
    rw [← lie_skew h X, h', neg_smul, neg_neg]
  let H := part a 0 h
  have hH := part_mem a 0 h
  have hHX : ⁅H,X⁆ = (2 : k) • X := by
    rw [show H = part a 0 h from rfl, ← part_lie a hx, add_zero, he,
      two_smul, part_add, part_self a hx]
  have hHr : H ∈ A.range := by
    refine ⟨part a (-s) f, ?_⟩
    change ⁅X,part a (-s) f⁆ = part a 0 ⁅X,f⁆
    rw [← part_lie_left a hx, show ULift.up r + -s = 0 from add_neg_cancel s]
  obtain ⟨Y, hY⟩ := Langlands.Algebra.exists_isSl2Triple_of_euler_mem_ad_range_bounded
    hne hA hp hHX hHr
  refine ⟨H, hH, part a (-s) Y, part_mem a (-s) Y, hY.h_ne_zero, ?_, hY.lie_h_e_nsmul, ?_⟩
  · rw [← part_lie_left a hx, show ULift.up r + -s = 0 from add_neg_cancel s,
      hY.lie_e_f, part_self a hH]
  · rw [show H = part a 0 h from rfl, ← part_lie_left a hH, zero_add,
      hY.lie_h_f_nsmul, part_neg, two_smul, two_smul, part_add]

end Langlands.Endoscopy.Weighted.GradedNilpotent
