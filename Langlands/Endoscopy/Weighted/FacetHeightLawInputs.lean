import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetQuotients

/-! # Grade kernels, fibre laws of heights and their comparison across fields

The full fixer of a position acts on the common grades through leading terms;
its *grade kernel* is the subgroup acting trivially on all of them. This module
states the single-field and the common inputs from which, together with
`TameReductionStatement` (module `FacetModelPieces`) at the base position, the
comparisons of `HeightLawStatement` follow:

* `GradeKernelVolumeStatement`: the mass of the grade kernel times the square
  root of the size of the grade of depth zero does not depend on the position
  (after Waldspurger 2009, §4.1);
* `SpecialTameStatement`: root values at a special position have denominators
  prime to the residue characteristic, so that `TameReductionStatement` applies
  there;
* `KernelRefinementStatement`: the law of the height on a coset of the joint
  grade kernel of an inclusion is its law on the coset of the grade kernel;
* `FibreLawStatement`: the law of the height on a coset of the grade kernel,
  after a translation with common grade maps, depends only on the permutations
  of the grades (after Waldspurger 2009, Proposition 4.5 and Corollary 4.6);
* `CommonTranslationStatement`: translations with common grade maps exist in
  both fields (after Waldspurger 2009, §6.9, (17));
* `InclusionImageStatement`: along chart inclusions, the full fixers of both
  fields have the same image in the permutations of the grades and of an
  enclosing grade.

It also proves that a reduction onto a residual group has the image of the
residual group (`Chart.Coordinates.Reduction.range_gradePerm`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- The permutations of all grades of the position induced by a residual group. -/
def Residual.gradePerm {t : Transport R k} {v : ToralPoint D ℚ} (M : Residual t v) :
    M.H →* ((d : ℚ) → Equiv.Perm (t.grade v d)) :=
  MonoidHom.pi fun d => MulAction.toPermHom M.H (t.grade v d)

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

namespace Chart.Coordinates

variable {C : Chart R P} (f : C.Coordinates) {t : Transport R k} {v : ToralPoint D ℚ}
  (hr : ∀ d, (f.leading v d).range = t.grade v d)

/-- The grade kernel: the elements of the full fixer acting trivially on every
common grade, as a subgroup of the rational points. -/
def gradeKernel : Subgroup (rationalPoints C.G) :=
  (f.gradePerm hr).ker.map (C.fixer v).subtype

/-- A reduction of the full fixer onto a residual group induces the same
permutations of the grades as the residual group, so both have the same image
in the permutations of all grades. -/
theorem Reduction.range_gradePerm {M : Residual t v} (U : f.Reduction M) :
    (f.gradePerm hr).range = M.gradePerm.range := by
  have key : ∀ g : C.fixer v, f.gradePerm hr g = M.gradePerm (U.red g) := by
    intro g
    funext d
    refine Equiv.ext fun z => ?_
    obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hr d) z
    rw [gradePerm_apply, gradeAct_reduce]
    exact U.equivariant d g X (f.latticeAct g d X) rfl _ _
  ext σ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨U.red g, (key g).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := U.onto h
    exact ⟨g, key g⟩

/-- A rational point carrying the geometric depth bounds of `v` to those of `w`,
the rational lattices of `v` onto those of `w`, and acting on the leading terms
through the given grade maps. Unlike `Chart.GradedMotion`, the central height of
the point is not prescribed. -/
structure GradedTranslation (v w : ToralPoint D ℚ) (g : rationalPoints C.G)
    (τ : ∀ d, t.grade v d ≃+ t.grade w d) : Prop where
  bounds : C.CarriesBounds v w g
  lattice (d : ℚ) (X : RationalLie.Space C.G) : g • X ∈ f.lattice w d ↔ X ∈ f.lattice v d
  leading (d : ℚ) (X : f.lattice v d) (a : t.grade v d) : f.leading v d X = a.val →
    f.leading w d ⟨g • X.val, (lattice d X.val).mpr X.property⟩ = (τ d a).val

end Chart.Coordinates

namespace Chart.Base

variable {C : Chart R P} {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

private local instance pt₀ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms₀ : MeasurableSpace (rationalPoints G) := borel _

/-- The mass of the grade kernel at a position, for the Haar measure giving the
integral points of the base model mass one. -/
def gradeKernelVolume (G₀ : C.Base v₀) (f : C.Coordinates) (hr : C.Realizes t)
    {z : ToralPoint D ℚ} (hz : t.Position z) : ℝ :=
  (RationalLie.groupHaar G₀.model).real (f.gradeKernel (fun d => hr.leading_range d hz f))

end Chart.Base

namespace Inherited

variable {I S T q : Set D.I} {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _

namespace At

variable (U : Y.At Z)

/-- The permutations of all grades of the position induced by the compact. -/
def gradePerm : U.compact.K →* ((d : ℚ) → Equiv.Perm (t.grade v d)) :=
  MonoidHom.pi fun d => U.action d

/-- The elements of the compact acting trivially on every grade of the position. -/
def gradeKernel : Subgroup (rationalPoints Y.C.G) :=
  U.gradePerm.ker.map U.compact.K.subtype

namespace Inclusion

variable {R₀ : Set D.I} {t₀ : Transport R₀ k} {Y₀ : Inherited t₀ S W v₀ e P}
  {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U} (i : U.Inclusion U₀)

/-- The permutations of all grades of the position together with the
permutation of one enclosing grade. -/
def jointPerm (d : ℚ) :
    U.compact.K →* ((d' : ℚ) → Equiv.Perm (t.grade v d')) × Equiv.Perm (t₀.grade v d) :=
  U.gradePerm.prod (i.action d)

/-- The elements of the compact acting trivially on every grade of the position
and on one enclosing grade. -/
def jointKernel (d : ℚ) : Subgroup (rationalPoints Y.C.G) :=
  (i.jointPerm d).ker.map U.compact.K.subtype

end Inclusion
end At

namespace Parabolic

variable (J : Y.Parabolic T q)

/-- The Haar mass of the `y ∈ K` for which `g y` has height `H`, divided by the
Haar mass of `K` (`heightMass`). When `K` is measurable of positive finite mass,
for example an open subgroup of a compact open subgroup, this is the probability
that `g y` has height `H` for `y` drawn from the normalized Haar measure on `K`;
when `K` has mass zero the quotient is zero. -/
def fibreLaw (K : Subgroup (rationalPoints Y.C.G)) (g : rationalPoints Y.C.G)
    (H : t.flat e T) : ℝ :=
  J.Q.heightMass K g (J.L.eval t e H)

end Parabolic
end Inherited

/-- **Volumes of grade kernels.** For a realized normalized chart over a
nonarchimedean local field with a base model at a position `v₀`, the mass of the
grade kernel at a position, multiplied by the square root of the number of
elements of the grade of depth zero, is the same at all positions. For points
of Waldspurger's set `V^d_(p)`, defined through the cocharacter grid with
denominators prime to the residue characteristic (Waldspurger 2009, §§1.3,
3.2), §4.1 gives the pro-unipotent radical
`G_{x,+}` of the full fixer at `x` the mass `q^{-dim Ḡ_x / 2}` for a single Haar
measure, and the grade of depth zero has `q^{dim Ḡ_x}` elements. The statement
asserts the identity at every position, and for the grade kernel in place of
`G_{x,+}`; both extensions are additional to the source. -/
def GradeKernelVolumeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v₀ z z' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ hr : C.Realizes t, t.Position v₀ →
    ∀ (G₀ : C.Base v₀) (f : C.Coordinates) (hz : t.Position z) (hz' : t.Position z'),
      G₀.gradeKernelVolume f hr hz * Real.sqrt (Nat.card (t.grade z 0)) =
        G₀.gradeKernelVolume f hr hz' * Real.sqrt (Nat.card (t.grade z' 0))

/-- **Special positions are tame.** At a special position of a realized chart,
every root value has denominator prime to the residue characteristic. A
special position lies on a wall of an affine root in the direction of every
relative root, and the values of affine roots lie in the tame grid of the
splitting field. -/
def SpecialTameStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy W → C.Realizes t → t.Position v₀ → C.Special v₀ →
    ∀ a : R, ¬ ringChar k ∣ (v₀ (D.datum.root a)).den

/-- **Refinement of the grade kernel along an inclusion.** In one field, the law
of the height of `g y` for `y` drawn from the joint grade kernel of an inclusion
is its law for `y` drawn from the grade kernel. In the expected proof, both
kernels contain the pro-unipotent radical of the full fixer and are contained in
its product with the bounded part of the centre, which lies in the special
compact and commutes with everything; the height is right invariant under the
special compact. -/
def KernelRefinementStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U₀ : Y₀.At Z₀}
      (i : U.Inclusion U₀) (J : Y.Parabolic T q) (g : rationalPoints Y.C.G) (H : t.flat e T),
      J.fibreLaw (i.jointKernel d) g H = J.fibreLaw U.gradeKernel g H

/-- **Fibre laws of the height** (Waldspurger 2009, Proposition 4.5 and
Corollary 4.6). For two realizations over nonarchimedean local fields with the
same common data, residual group and parabolic roots, and translations `m`, `m'`
from `v` to `v'` with the same grade maps and the same central height, the law
of the height of `m x y`, for `y` drawn from the grade kernel, is the same for
elements `x`, `x'` of the two compacts inducing the same permutations of the
grades. For points of `V^d_(p)`, Waldspurger proves the corresponding fact for
chosen lifts of a common element of the reduced normalizer and cosets of the
pro-unipotent radical: the integral is a function on the common reductive
quotient, computed in the Iwahori–Hecke algebra. Waldspurger §4.4 identifies
that algebra across fields: the characteristic functions of Iwahori double
cosets divided by the Iwahori mass satisfy the relations of §4.2, including
`(T + 1)(T - q_s) = 0`. He cites Cartier 1979, Theorem 3.6, whose printed
quadratic relation uses a different sign convention. The statement asserts
it at all positions, for grade kernels, and for all translations with common
grade maps and central height. -/
def FibreLawStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v v' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z)
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (b : t.flat e R) (τ : ∀ d, t.grade v d ≃+ t.grade v' d)
      (m : rationalPoints Y.C.G) (m' : rationalPoints Y'.C.G),
    Y.f.GradedTranslation v v' m τ → Y'.f.GradedTranslation v v' m' τ →
    valuationHeight Y.C.G m = Y.C.eval t e b → valuationHeight Y'.C.G m' = Y'.C.eval t e b →
    ∀ (g : U.compact.K) (g' : U'.compact.K), U.gradePerm g = U'.gradePerm g' →
    ∀ H, J.fibreLaw U.gradeKernel (m * g.val) H = J'.fibreLaw U'.gradeKernel (m' * g'.val) H

/-- **Translations with common grade maps.** If both realizations have rational
points carrying the depth bounds of `v` to those of `v'` with the same central
height, then they have such points acting on the grades through the same grade
maps. The witnesses are not required to be related to the given points or to
lie in a normalizer. Waldspurger 2009, §6.9, (17), writes an element moving one
point of the building to another as a lift of an element of the common reduced
normalizer times an element of the full fixer, and §3.9, (4), identifies the
induced maps of the reductive quotients. The source gives neither a common
action on every rational grade nor such points for a prescribed central height;
carrying depth bounds constrains only the root directions. -/
def CommonTranslationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v v' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'} (b : t.flat e R)
      (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G),
    Y.C.CarriesBounds v v' n → Y'.C.CarriesBounds v v' n' →
    valuationHeight Y.C.G n = Y.C.eval t e b → valuationHeight Y'.C.G n' = Y'.C.eval t e b →
    ∃ (τ : ∀ d, t.grade v d ≃+ t.grade v' d) (m : rationalPoints Y.C.G)
      (m' : rationalPoints Y'.C.G),
      Y.f.GradedTranslation v v' m τ ∧ Y'.f.GradedTranslation v v' m' τ ∧
        valuationHeight Y.C.G m = Y.C.eval t e b ∧ valuationHeight Y'.C.G m' = Y'.C.eval t e b

/-- **Images along inclusions.** For chart inclusions of the compacts of two
realizations with the same common data and residual groups, the two compacts
have the same image in the permutations of all grades of the position together
with one enclosing grade. Waldspurger 2009, §§5.2–5.3, treats the inclusion of
a Levi subgroup at `(v, r) ∈ V^d_(p) × ℤ_(p)`, where an element of the Levi acts
through its reduction in the enclosing group. The statement asserts the equality of images for every chart
inclusion, position and rational depth. -/
def InclusionImageStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U' : Y'.At Z}
      {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀} (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
    (i.jointPerm d).range = (i'.jointPerm d).range

end Langlands.Endoscopy.Weighted.Facet
