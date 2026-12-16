import Langlands.Geometry.Perverse.GeometricEvaluation
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalars

/-! # Exactness and detection of vanishing at a geometric point -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

variable (ℓ : ℕ) [Fact ℓ.Prime]

instance fieldFiberPreservesFiniteLimits (K : Type u) [Field K] [IsAlgClosed K] :
    PreservesFiniteLimits (fieldFiber K ℓ) := by
  unfold fieldFiber
  infer_instance

instance fiberPreservesFiniteLimits (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits (fiber ℓ X x) := by
  unfold fiber
  infer_instance

/-- Over a quasi-compact quasi-separated scheme with at most one point, matrices
between finite free modules can be reduced by pivoting on any nonzero entry. -/
theorem finiteFreeOfSubsingleton (W : Scheme.{u}) [CompactSpace W] [QuasiSeparatedSpace W]
    [Subsingleton W] (N : Modules ℓ W) (hN : Mod.IsFinitelyPresented (coeff ℓ W) N) :
    Mod.IsFree (coeff ℓ W) N := by
  obtain ⟨n, m, φ, ⟨e⟩⟩ := hN
  obtain ⟨d, -, -, ⟨e'⟩⟩ := exists_le_iso_cokernel_biproduct_fin
    (isIso_of_ne_zero_of_subsingleton (W := W)) φ
  exact ⟨d, ⟨e ≪≫ e'⟩⟩

/-- Ordinary evaluation detects zero on finitely presented internal modules over
an algebraically closed field, by the regular summand in any positive rank. -/
theorem isZero_of_fieldFiber (K : Type u) [Field K] [IsAlgClosed K]
    (N : Modules ℓ (Spec (.of K))) (hN : Mod.IsFinitelyPresented (coeff ℓ _) N)
    (hz : IsZero ((fieldFiber K ℓ).obj N)) : IsZero N := by
  obtain ⟨d, ⟨e⟩⟩ := finiteFreeOfSubsingleton ℓ _ N hN
  rw [e.isZero_iff]
  by_cases hd : d = 0
  · subst d
    exact isZero_finiteFree_zero _
  let A := coeff ℓ (Spec (.of K))
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  let r : Retract (Mod.regular A) (Mod.finiteFree A d) :=
    ⟨biproduct.ι (fun _ : Fin d ↦ Mod.regular A) i,
      biproduct.π (fun _ : Fin d ↦ Mod.regular A) i, biproduct.ι_π_self _ i⟩
  have h := (r.map (fieldFiber K ℓ)).isZero (hz.of_iso ((fieldFiber K ℓ).mapIso e).symm)
  have := ModuleCat.subsingleton_of_isZero h
  have := (fieldRegularCoordinates K ℓ).surjective.subsingleton
  exact (zero_ne_one (α := PadicAlgCl ℓ) (Subsingleton.elim 0 1)).elim

/-- Evaluate at a specified geometric point with algebraically closed source field. -/
def evaluateAt (X : Scheme.{u}) (K : Type u) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ X) : Modules ℓ X ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ) :=
  upperStar (Profinite.padicAlgClRingObj ℓ) s ⋙ fieldFiber K ℓ

/-- Vanishing can be tested by evaluating the pullback to any one algebraically
closed field above the point. -/
theorem isZero_fieldFiber_iff (X : Scheme.{u}) (x : X)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
    (hx : ∀ y, s y = x)
    (M : Modules ℓ X) (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) :
    IsZero ((evaluateAt ℓ X K s).obj M) ↔
      x ∈ stalkZeroLocus ℓ M := by
  specialize hx (IsLocalRing.closedPoint K)
  constructor
  · intro h
    have hfp := isFinitelyPresented_upperStar_of_isConstructibleModuleObject
      (Profinite.padicAlgClRingObj ℓ) (Field.toIsField K) IsField.isSepClosed_toField hM
      s
    have hz := isZero_of_fieldFiber ℓ _ _ hfp h
    exact hx ▸ mem_stalkZeroLocus_of_isZero_upperStar hM s hz
  · intro h
    exact (fieldFiber K ℓ).map_isZero (h K s hx)

theorem geometricPoint_apply (X : Scheme.{u}) (x : X)
    (y : Spec (.of (AlgebraicClosure (X.residueField x)))) : geometricPoint X x y = x := by
  unfold geometricPoint
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem fiber_eq_evaluateAt (X : Scheme.{u}) (x : X) :
    fiber ℓ X x = evaluateAt ℓ X _ (geometricPoint X x) := by
  unfold fiber evaluateAt
  rfl

theorem isZero_fiber_iff (X : Scheme.{u}) (x : X) (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) :
    IsZero ((fiber ℓ X x).obj M) ↔ x ∈ stalkZeroLocus ℓ M := by
  rw [fiber_eq_evaluateAt]
  exact isZero_fieldFiber_iff ℓ X x _ (geometricPoint X x) (geometricPoint_apply X x) M hM

theorem geometricEvaluation : GeometricEvaluationStatement.{u} := by
  intro ℓ _ X x
  exact ⟨inferInstance, fun S hS ↦ hS.map_of_exact (fiber ℓ X x), isZero_fiber_iff ℓ X x⟩

end Langlands.Geometry.Perverse
