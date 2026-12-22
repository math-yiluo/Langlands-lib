import Langlands.Endoscopy.GenericIntertwining.LeftNormalized
import Langlands.Group.GL.Basic

/-! # Arthur's measures on same-Levi quotients of matrix groups

For a group `G` of invertible `D × D` matrices over a field `L`, a finite family `X` of
nilpotent matrices (the root vectors of a Chevalley basis), a field `F` over which `L` is an
algebra, a measure `μF` on `F` and a scaling factor for each root vector: the roots whose
root groups `t ↦ exp (t X_α)`, `t ∈ F`, lie in one unipotent radical but not in another, the
coset map into `(N ∩ N') \ N'`, and Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}`, the image
under `t ↦ (N_Q ∩ N_{Q'}) exp (∑_α t_α X_α)` of the product of copies of `μF` over the roots
of `N_{Q'}` that are not roots of `N_Q`, scaled by the product of their factors (Arthur 2013,
§2.3, p. 82; AGIKMS, §1.2, p. 17).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

namespace ArthurMeasure

variable {L : Type v} [Field L] {D : ℕ}

/-- The exponential polynomial `∑_{k < D} A^k / k!`, the exponential of a nilpotent `D × D`
matrix. -/
def expMat (A : Matrix (Fin D) (Fin D) L) : Matrix (Fin D) (Fin D) L :=
  ∑ k ∈ Finset.range D, ((k.factorial : L)⁻¹) • A ^ k

/-- The matrix `A` is the matrix of an element of the subgroup `H` of `G`. -/
def MatrixIn {G : Subgroup (GeneralLinear D L)} (H : Subgroup G)
    (A : Matrix (Fin D) (Fin D) L) : Prop :=
  ∃ g ∈ H, (((g : G) : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) = A

open scoped Classical in
/-- The indices `α` of the root vectors whose root groups `t ↦ exp (t X_α)`, `t ∈ F`, lie in
`N'` but not in `N`. For the unipotent radicals of two parabolics with the same Levi factor
containing the torus of the root vectors, these are the roots of `N' ∩ N̄`, where `N̄` is the
radical opposite to `N`. -/
def movingRoots (F : Type w) [Field F] [Algebra F L] {ι : Type u} [Fintype ι]
    (X : ι → Matrix (Fin D) (Fin D) L) {G : Subgroup (GeneralLinear D L)}
    (N N' : Subgroup G) : Finset ι :=
  Finset.univ.filter fun q =>
    (∀ t : F, MatrixIn N' (expMat (t • X q))) ∧ ¬ ∀ t : F, MatrixIn N (expMat (t • X q))

open scoped Classical in
/-- The coset in `(N ∩ N') \ N'` of a matrix of an element of `N'` (that element is unique);
the base point for any other matrix. -/
def cosetOf {G : Subgroup (GeneralLinear D L)} {N N' : Subgroup G}
    (A : Matrix (Fin D) (Fin D) L) : WeylQuotient N N' 1 :=
  if h : ∃ x : N', ((((x : G) : GeneralLinear D L)) : Matrix (Fin D) (Fin D) L) = A then
    Quotient.mk _ (Classical.choose h)
  else Quotient.mk _ 1

end ArthurMeasure

open ArthurMeasure in
/-- Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}`, Borel for the quotient topology: the image
of the product of copies of the measure `μF` on `F`, one for each root `α` of
`movingRoots F X Q.N Q'.N`, under `t ↦ (N_Q ∩ N_{Q'}) exp (∑_α t_α X_α)`, multiplied by the
product of the factors `c α` of these roots. With `X` a Chevalley basis of the root spaces,
`μF` the measure on `F` that is self-dual with respect to `ψ` and `c` the factors that turn
the product measure on each root space into the measure that `X` and `μF` determine there,
this is the measure of Arthur (2013), §2.3, p. 82. -/
def arthurMeasure {L : Type v} [Field L] {D : ℕ} {F : Type w} [Field F] [Algebra F L]
    [MeasurableSpace F] (μF : Measure F) {ι : Type u} [Fintype ι]
    (X : ι → Matrix (Fin D) (Fin D) L) (c : ι → ℝ≥0∞)
    {G : Subgroup (GeneralLinear D L)} [TopologicalSpace G] {M : Subgroup G}
    (Q Q' : LeviParabolic M) : @Measure (WeylQuotient Q.N Q'.N 1) (borel _) :=
  (∏ q ∈ movingRoots F X Q.N Q'.N, c q) •
    @Measure.map _ _ _ (borel _)
      (fun t : movingRoots F X Q.N Q'.N → F =>
        cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q)))
      (Measure.pi fun _ => μF)

end Langlands.Endoscopy.GenericIntertwining
