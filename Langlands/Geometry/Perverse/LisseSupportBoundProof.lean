import Langlands.Geometry.Perverse.LisseSupportBound
import Langlands.Geometry.Perverse.OrdinaryBoundsProof

/-! # The generic point detects the upper bound for lisse cohomology -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A locally free module on an irreducible scheme over a field vanishes if
its geometric fibre at the generic point vanishes. -/
theorem isZero_of_generic_fiber {F : Type u} [Field F] (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Over (Spec (.of F))) [IrreducibleSpace X.left] (M : Modules ℓ X.left)
    (hM : ProEtale.IsLocallyFree (coeff ℓ X.left) M)
    (h : IsZero ((fiber ℓ X.left (genericPoint X.left)).obj M)) : IsZero M := by
  have hp := hM.isLocallyFinitelyPresented
  have hg := (isZero_fiber_iff ℓ X.left _ M hM.isConstructibleModuleObject).mp h
  refine isZero_of_locallyPresented ℓ M hp fun x ↦ ?_
  have h' := fiberRankFun_eq_of_specializes X hp (genericPoint_specializes x)
  obtain ⟨U, hU⟩ := hp
  have hu := isFinitelyPresented_upperStar_of_isLocallyFinitelyPresented hU
  exact (mem_stalkZeroLocus_iff_fiberRankFun_eq_zero U hu x).mpr
    (h'.symm.trans ((mem_stalkZeroLocus_iff_fiberRankFun_eq_zero U hu _).mp hg))

theorem lisseSupportBound : LisseSupportBoundStatement.{u} := by
  intro F _ ℓ _ X _ d hd K hl n
  refine ⟨fun hK ↦ ?_, le_of_ordinary ℓ K n d hd.le⟩
  refine (DerivedCategory.isLE_iff K.obj _).mpr fun i hi ↦ ?_
  apply isZero_of_generic_fiber ℓ X _ (hl i)
  by_contra hn
  obtain ⟨hi', hdim⟩ := hK (genericPoint X.left) i hn
  rw [genericPoint_closure, IsHomeomorph.topologicalKrullDim_eq _
    (Homeomorph.Set.univ X.left).isHomeomorph, hd] at hdim
  have : d ≤ (n - i).toNat := Nat.cast_le.mp hdim
  omega

end Langlands.Geometry.Perverse
