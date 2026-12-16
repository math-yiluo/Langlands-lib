import Langlands.AlgebraicGeometry.Picard.LineBundlePullback
import Langlands.AlgebraicGeometry.SmoothReducedProof
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.GlobalSectionsBijective

/-! # Numerical invariants of the curve and its twisting bundle

Ngô, Chapter 4, standing conventions on p. 56. Use the cohomological
genus and degree of the curve over its specified field of definition.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.Curve

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (D : LineBundle X.left)

/-- The arithmetic genus relative to the given structure map. -/
abbrev genus : ℕ :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  Scheme.arithmeticGenus k X.left

/-- Degree as the difference of Euler characteristics of `D` and the unit. -/
abbrev degree : ℤ :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  Scheme.Modules.degree k D.obj

/-- Dimension of the coherent cohomology of the given line bundle. -/
abbrev h (i : ℕ) : ℕ :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  Scheme.Modules.finrankH k D.obj i

/-- A choice of square root includes the identification of its square with `D`. -/
structure SquareRoot where
  root : LineBundle X.left
  square : root.obj ⊗ₘ root.obj ≅ D.obj

/-- The local trivializations by restriction give trivializations by pullback. -/
theorem invertible : Scheme.Modules.IsInvertible D.obj := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨e⟩⟩ := D.property x
  exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app D.obj).symm ≪≫ e⟩⟩

section Proper

variable [IsProper X.hom] (K : Type u) [Field K] [Algebra k K]

/-- The extension of `X` along the specified field homomorphism. -/
abbrev extend := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj X

/-- Pullback of the twisting bundle to the extended curve. -/
abbrev extendBundle : LineBundle (extend X K).left :=
  (LineBundle.pullback (Limits.pullback.fst X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj D

theorem genus_extend : genus (extend X K) = genus X := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  exact Scheme.arithmeticGenus_pullback (k := k) (X := X.left) (K := K)

theorem degree_extend : degree (extend X K) (extendBundle X D K) = degree X D := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have := invertible X D
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible D.obj
  exact Scheme.Modules.degree_pullback (k := k) K D.obj

theorem h_extend (i : ℕ) : h (extend X K) (extendBundle X D K) i = h X D i := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have := invertible X D
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible D.obj
  exact Scheme.Modules.finrankH_pullback (k := k) K D.obj i

end Proper

section SmoothCurve

variable [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]

theorem degree_square (R : SquareRoot X D) : degree X D = 2 * degree X R.root := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  have := invertible X R.root
  rw [two_mul]
  exact (Scheme.Modules.degree_congr k R.square.symm).trans
    (Scheme.Modules.degree_tensorObj (k := k) R.root.obj R.root.obj)

variable [GeometricallyConnected X.hom]

/-- The constants of the curve come from the ground field. -/
theorem constants :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    Scheme.GlobalSectionsBijective k X.left := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have : GeometricallyConnected (X.left ↘ Spec (.of k)) := ‹GeometricallyConnected X.hom›
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : GeometricallyReduced (X.left ↘ Spec (.of k)) :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth X.hom
  exact Scheme.GlobalSectionsBijective.of_geometricallyConnected

/-- In degree above `2g - 2`, the first cohomology has dimension zero. -/
theorem h_one_eq_zero (hd : 2 * (genus X : ℤ) - 2 < degree X D) : h X D 1 = 0 := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  have := constants X
  have := invertible X D
  apply Scheme.Modules.finrankH_one_eq_zero_of_degree (k := k) D.obj
  change 2 * (genus X : ℤ) - 1 ≤ degree X D
  omega

/-- Vanishing on the cohomology group itself. -/
theorem H_one_subsingleton (hd : 2 * (genus X : ℤ) - 2 < degree X D) :
    Subsingleton (Scheme.Modules.H D.obj 1) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have := invertible X D
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible D.obj
  exact (Module.finrank_zero_iff (R := k)).mp (h_one_eq_zero X D hd)

/-- The dimension of the space of global sections in the same range. -/
theorem h_zero_eq (hd : 2 * (genus X : ℤ) - 2 < degree X D) :
    (h X D 0 : ℤ) = degree X D + 1 - genus X := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  have := constants X
  have := invertible X D
  apply Scheme.finrankH_zero_eq (k := k) D.obj
  change 2 * (genus X : ℤ) - 1 ≤ degree X D
  omega

end SmoothCurve
end Langlands.Ngo.Hitchin.Curve
