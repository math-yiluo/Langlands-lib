import Langlands.Endoscopy.Weighted.FacetHeightLawInputs
import Langlands.Endoscopy.Weighted.FacetLatticeTopology

/-! # Lie lattice masses and grade-kernel masses

Two inputs for `GradeKernelVolumeStatement` (module `FacetHeightLawInputs`),
stated for a Haar measure on the rational Lie algebra with its module topology:

* `LatticeMassProductStatement`: the product of the masses of the depth-zero
  lattice and of the strict depth-zero lattice does not depend on the position;
* `GradeKernelLieMassStatement`: for a suitable Haar measure on the Lie algebra,
  the mass of the grade kernel is proportional to the mass of the strict
  depth-zero lattice, with a factor that does not depend on the position. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u

/-- **Products of lattice masses.** For a realized normalized chart over a
nonarchimedean local field and any Haar measure on its rational Lie algebra,
the mass of the depth-zero lattice `𝔤_{z,0}` times the mass of the strict
depth-zero lattice `𝔤_{z,0+}` is the same at all positions `z`. This is the
shape of Lie algebra duality: for a suitable nondegenerate invariant form and
additive character, the lattice dual to `𝔤_{z,0+}` is `𝔤_{z,0}`, and for the
corresponding self-dual Haar measure the masses of a lattice and of its dual
have product one. -/
def LatticeMassProductStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {z z' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position z → t.Position z' →
    ∀ (f : C.Coordinates) (m : Measure (RationalLie.Space C.G)) [m.IsAddHaarMeasure],
      m.real (f.lattice z 0 : Set (RationalLie.Space C.G)) *
          m.real (f.strict z 0 : Set (RationalLie.Space C.G)) =
        m.real (f.lattice z' 0 : Set (RationalLie.Space C.G)) *
          m.real (f.strict z' 0 : Set (RationalLie.Space C.G))

/-- **Grade-kernel masses against Lie masses.** Under the hypotheses of
`GradeKernelVolumeStatement`, some Haar measure `ν` on the rational Lie algebra
satisfies `vol(A_z) ν(𝔤_{z',0+}) = vol(A_{z'}) ν(𝔤_{z,0+})` for the masses
`vol(A_z)` of the grade kernels of `Chart.Base.gradeKernelVolume`, that is, the
ratio `vol(A_z) / ν(𝔤_{z,0+})` does not depend on the position. The identity is
homogeneous in `ν`, so by uniqueness of Haar measure it then holds for every
Haar measure. -/
def GradeKernelLieMassStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v₀ z z' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ hr : C.Realizes t, t.Position v₀ →
    ∀ (G₀ : C.Base v₀) (f : C.Coordinates) (hz : t.Position z) (hz' : t.Position z'),
      ∃ ν : Measure (RationalLie.Space C.G), ν.IsAddHaarMeasure ∧
        G₀.gradeKernelVolume f hr hz * ν.real (f.strict z' 0 : Set (RationalLie.Space C.G)) =
          G₀.gradeKernelVolume f hr hz' * ν.real (f.strict z 0 : Set (RationalLie.Space C.G))

end Langlands.Endoscopy.Weighted.Facet
