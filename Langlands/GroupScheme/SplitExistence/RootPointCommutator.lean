import Langlands.GroupScheme.SplitExistence.IntegralCommutatorTerms
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs

/-! # Integral Chevalley commutator terms on rational points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.GroupScheme.SplitExistence

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base}

namespace CommutatorTerm

variable {α β : J}

/-- Replace the coefficient by `ε(root)⁻¹ ε(α)^i ε(β)^j c`. -/
def rescale (q : CommutatorTerm P α β) (ε : J → ℤˣ) : CommutatorTerm P α β :=
  { q with coefficient :=
    (((ε q.root)⁻¹ : ℤˣ) : ℤ) * (ε α : ℤ) ^ q.i * (ε β : ℤ) ^ q.j * q.coefficient }

/-- The new parameter in the rescaled output coordinate equals the old parameter evaluated
in the rescaled input coordinates. -/
theorem rescale_parameter (q : CommutatorTerm P α β) (ε : J → ℤˣ)
    {R : Type*} [CommRing R] (s t : R) :
    ((ε q.root : ℤ) : R) * (q.rescale ε).parameter s t =
      q.parameter (((ε α : ℤ) : R) * s) (((ε β : ℤ) : R) * t) := by
  calc
    _ = (((ε q.root : ℤ) : R) * ((((ε q.root)⁻¹ : ℤˣ) : ℤ) : R)) *
        q.parameter (((ε α : ℤ) : R) * s) (((ε β : ℤ) : R) * t) := by
      simp only [rescale, parameter, Int.cast_mul, Int.cast_pow, mul_pow]
      ring
    _ = _ := by rw [← Int.cast_mul, Units.mul_inv, Int.cast_one, one_mul]

end CommutatorTerm

namespace ChevalleyData.ChevGroup

variable {C : ChevalleyData P b} {k : Type u} [Field k] (G : C.ChevGroup k)

/-- The root point in the coordinate scaled by the integral unit `ε j`. -/
def rescaledRootPt (ε : J → ℤˣ) (j : J) (s : k) : rationalPoints G.H :=
  G.rootPt j (((ε j : ℤ) : k) * s)

end ChevalleyData.ChevGroup

section MatrixPoints

variable {C : ChevalleyData P b} {k : Type u} [Field k] (G : C.ChevGroup k)

private def pointsGL : rationalPoints G.H →* GL (Fin C.n) Γ(Spec (CommRingCat.of k), ⊤) :=
  (GeneralLinear.pointsEquiv (Fin C.n) (CommRingCat.of k) _).toMonoidHom.comp
    (rationalPoints.map G.i)

private theorem pointsGL_injective : Function.Injective (pointsGL G) := fun _ _ h =>
  G.mono_i.right_cancellation _ _
    ((GeneralLinear.pointsEquiv (Fin C.n) (CommRingCat.of k) _).injective h)

private theorem pointsGL_rootPt (j : J) (s : k) :
    pointsGL G (G.rootPt j s) = C.x j ((Scheme.ΓSpecIso (CommRingCat.of k)).inv s) :=
  G.pointsEquiv_rootPt j s

end MatrixPoints

namespace ChevalleyLieData

variable (D : ChevalleyLieData P b) [Finite J] [P.IsReduced]

/-- The same ordered list with coefficients for the rescaled coordinates. -/
def rescaledCommutatorTerms (α β : J) (hopp : P.root α ≠ -P.root β) (ε : J → ℤˣ) :
    List (CommutatorTerm P α β) :=
  (D.commutatorExpansion α β hopp).terms.map (fun q => q.rescale ε)

theorem rescaledCommutatorTerms_ordered (α β : J) (hopp : P.root α ≠ -P.root β) (ε : J → ℤˣ) :
    let h := (D.commutatorExpansion α β hopp).height
    (D.rescaledCommutatorTerms α β hopp ε).Pairwise (fun p q =>
      p.root ≠ q.root ∧ h (P.root p.root) ≤ h (P.root q.root)) :=
  List.pairwise_map.mpr (D.commutatorExpansion α β hopp).ordered

@[simp]
theorem rescaledCommutatorTerms_same (α : J) (hopp : P.root α ≠ -P.root α) (ε : J → ℤˣ) :
    D.rescaledCommutatorTerms α α hopp ε = [] := by
  simp [rescaledCommutatorTerms]

variable {k : Type u} [Field k] (G : D.toChevalleyData.ChevGroup k)

/-- The integral list gives the commutator of the actual raw root points over any field. -/
theorem rootPt_commutator (α β : J) (hopp : P.root α ≠ -P.root β) (s t : k) :
    ⁅G.rootPt α s, G.rootPt β t⁆ =
      ((D.commutatorExpansion α β hopp).terms.map
        (fun q => G.rootPt q.root (q.parameter s t))).prod := by
  let ρ : k →+* Γ(Spec (CommRingCat.of k), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hρ (q : CommutatorTerm P α β) :
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv (q.parameter s t) = q.parameter (ρ s) (ρ t) := by
    change ρ (q.parameter s t) = _
    simp only [CommutatorTerm.parameter, map_mul, map_intCast, map_pow]
  apply pointsGL_injective G
  simp only [commutatorElement_def, map_mul, map_inv, map_list_prod, List.map_map,
    Function.comp_def, pointsGL_rootPt]
  rw [← ChevalleyData.x_neg, ← ChevalleyData.x_neg]
  apply Units.ext
  rw [← Units.coeHom_apply, ← Units.coeHom_apply]
  simp only [map_mul, map_list_prod, List.map_map, Function.comp_def, Units.coeHom_apply,
    ChevalleyData.coe_x, hρ]
  exact (D.commutatorExpansion α β hopp).specialize (ρ s) (ρ t)

/-- The rescaled list gives the commutator in the rescaled root coordinates. -/
theorem rescaledRootPt_commutator (α β : J) (hopp : P.root α ≠ -P.root β) (ε : J → ℤˣ)
    (s t : k) :
    ⁅G.rescaledRootPt ε α s, G.rescaledRootPt ε β t⁆ =
      ((D.rescaledCommutatorTerms α β hopp ε).map
        (fun q => G.rescaledRootPt ε q.root (q.parameter s t))).prod := by
  simp only [ChevalleyData.ChevGroup.rescaledRootPt, rescaledCommutatorTerms, List.map_map,
    Function.comp_def, D.rootPt_commutator G α β hopp]
  refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
  exact congrArg (G.rootPt q.root) (q.rescale_parameter ε s t).symm

end ChevalleyLieData

end Langlands.GroupScheme.SplitExistence
