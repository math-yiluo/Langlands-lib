import Langlands.Stabilization.Ordinary.Spectral.SourceFullTrace
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Heights detected by connected unitary twists -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)

/-- The height quotient with its torsion removed. -/
abbrev SourceFreeHeight :=
  SourceHeightQuotient C ⧸ Submodule.torsion ℤ (SourceHeightQuotient C)

/-- Pass to heights modulo torsion. -/
abbrev sourceFreeProjection : SourceHeightQuotient C →ₗ[ℤ] SourceFreeHeight C :=
  (Submodule.torsion ℤ (SourceHeightQuotient C)).mkQ

theorem sourceHeightQuotient_finite_type : Module.Finite ℤ (SourceHeightQuotient C) := by
  have : AddGroup.FG (valuationLattice X.G) := Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_basis ((Pi.basisFun ℝ (Fin (Plancherel.rationalImageRank X.G))).restrictScalars ℤ))
  exact Module.Finite.iff_addGroup_fg.mpr (by unfold SourceHeightQuotient; infer_instance)

theorem sourceFreeProjection_finite (a : SourceFreeHeight C) :
    {q : SourceHeightQuotient C | sourceFreeProjection C q = a}.Finite := by
  have := sourceHeightQuotient_finite_type C
  let N := Submodule.torsion ℤ (SourceHeightQuotient C)
  have : Finite N := Module.finite_of_fg_torsion N Submodule.torsion_isTorsion
  obtain ⟨r, rfl⟩ := N.mkQ_surjective a
  refine (Set.finite_range (fun t : N => t.val + r)).subset ?_
  intro q hq
  have he : q - r ∈ N := (Submodule.Quotient.eq N).mp hq
  exact ⟨⟨q - r, he⟩, sub_add_cancel q r⟩

section Free
variable {B : Type*} [AddCommGroup B]

/-- Real additive functionals give unitary characters. -/
def expHeightCharacter (l : B →+ ℝ) : Multiplicative B →* Circle where
  toFun x := Circle.exp (l x.toAdd)
  map_one' := by rw [toAdd_one, map_zero, Circle.exp_zero]
  map_mul' x y := by rw [toAdd_mul, map_add, Circle.exp_add]

theorem exists_expHeightCharacter [Module.Free ℤ B] (χ : Multiplicative B →* Circle) :
    ∃ l : B →+ ℝ, expHeightCharacter l = χ := by
  let b := Module.Free.chooseBasis ℤ B
  let v := fun i => Complex.arg (χ (Multiplicative.ofAdd (b i)) : ℂ)
  let l : B →ₗ[ℤ] ℝ := b.constr ℤ v
  let u : B →+ Additive Circle := χ.toAdditive
  have he : (Circle.expHom.comp l.toAddMonoidHom).toIntLinearMap = u.toIntLinearMap := by
    refine b.ext fun i => ?_
    change Additive.ofMul (Circle.exp (l (b i))) = Additive.ofMul (χ (Multiplicative.ofAdd (b i)))
    rw [show l (b i) = v i from b.constr_basis ℤ v i]
    exact congrArg Additive.ofMul (Circle.exp_arg _)
  refine ⟨l.toAddMonoidHom, ?_⟩
  apply MonoidHom.ext
  intro x
  exact congrArg (fun z : Additive Circle => z.toMul) (DFunLike.congr_fun he x.toAdd)

/-- The character of the additive parameter group indexed by a free height. -/
def heightFrequency (a : B) : Multiplicative (B →+ ℝ) →* ℂ where
  toFun l := Circle.exp (l.toAdd a)
  map_one' := by simp
  map_mul' l m := by simp [Circle.exp_add]

theorem heightFrequency_injective [Module.Free ℤ B] : Function.Injective (heightFrequency (B := B)) := by
  intro a b he
  by_contra hn
  obtain ⟨χ, hχ⟩ := unitary_separates_height hn
  obtain ⟨l, rfl⟩ := exists_expHeightCharacter χ
  exact hχ (DFunLike.congr_fun he (Multiplicative.ofAdd l))

theorem heightFrequency_independent [Module.Free ℤ B] :
    LinearIndependent ℂ (fun a : B => (heightFrequency a : Multiplicative (B →+ ℝ) → ℂ)) :=
  (linearIndependent_monoidHom _ ℂ).comp _ heightFrequency_injective

end Free

theorem sourceFreeHeight_independent :
    LinearIndependent ℂ (fun a : SourceFreeHeight C =>
      (heightFrequency a : Multiplicative (SourceFreeHeight C →+ ℝ) → ℂ)) := by
  have := sourceHeightQuotient_finite_type C
  exact heightFrequency_independent

end Langlands.Stabilization.Ordinary.Spectral
