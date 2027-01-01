import Langlands.Endoscopy.Weighted.FacetTranslatedLaw
import Langlands.Endoscopy.Weighted.FacetNormalizerCells
import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetGradeRestriction
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # The translated joint height law as a joint law at the target position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section GradeMove

variable {D : BasedDatum.{i,x,y}} {R R₀ : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {t₀ : Transport R₀ k} {h : R ⊆ R₀} {v v' : ToralPoint D ℚ}

namespace Transport.Restricts

/-- Include a grade of the smaller transport, apply an enclosing grade map,
and project back to the smaller transport. -/
def gradeMap (hs : t₀.Restricts t h) (τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d) (d : ℚ) :
    t.grade v d →+ t.grade v' d :=
  (hs.projectGrade v' d).comp ((τ₀ d).toAddMonoidHom.comp (hs.includeGrade v d))

theorem gradeMap_apply (hs : t₀.Restricts t h) (τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d)
    (d : ℚ) (z : t.grade v d) :
    hs.gradeMap τ₀ d z = hs.projectGrade v' d (τ₀ d (hs.includeGrade v d z)) := rfl

/-- The additive isomorphisms given by bijective restricted grade maps. -/
def gradeMove (hs : t₀.Restricts t h) (τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d)
    (hb : ∀ d, Function.Bijective (hs.gradeMap τ₀ d)) (d : ℚ) : t.grade v d ≃+ t.grade v' d :=
  AddEquiv.ofBijective (hs.gradeMap τ₀ d) (hb d)

theorem gradeMove_apply (hs : t₀.Restricts t h) (τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d)
    (hb : ∀ d, Function.Bijective (hs.gradeMap τ₀ d)) (d : ℚ) (z : t.grade v d) :
    hs.gradeMove τ₀ hb d z = hs.gradeMap τ₀ d z := rfl

end Transport.Restricts
end GradeMove

section Restriction

variable {D : BasedDatum.{i,x,y}} {R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {h : R ⊆ R₀} {v v' : ToralPoint D ℚ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {C₀ : Chart R₀ P} {j : C.G ⟶ C₀.G}
  {f : C.Coordinates} {f₀ : C₀.Coordinates}

/-- The tangent map of a homomorphism intertwines the adjoint actions of
rational points. -/
theorem targetMap_smul (j : C.G ⟶ C₀.G) (n : rationalPoints C.G) (X : RationalLie.Space C.G) :
    Lie.targetMapLinear j F (n • X) = rationalPoints.map j n • Lie.targetMapLinear j F X :=
  (LeviDescentActual.smul_targetMapLieHom j n X).symm

namespace Chart.Coordinates.Restricts

variable (hf : f₀.Restricts f h j) {n : rationalPoints C.G}
  {τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d}
  (h₀ : Chart.GradedMotion f₀ v v' (rationalPoints.map j n) τ₀)

include hf h₀ in
/-- A graded motion of the enclosing coordinates moves the lattices of the
restricted coordinates. -/
theorem smul_mem_lattice_iff (d : ℚ) (X : RationalLie.Space C.G) :
    n • X ∈ f.lattice v' d ↔ X ∈ f.lattice v d := by
  rw [← hf.lattice, targetMap_smul, h₀.lattice, hf.lattice]

include hf h₀ in
/-- Including the reduction of a moved vector gives the enclosing grade map
applied to the included reduction. -/
theorem include_reduce_smul (hs : t₀.Restricts t h) {d : ℚ}
    (hv : (f.leading v d).range ≤ t.grade v d) (hv' : (f.leading v' d).range ≤ t.grade v' d)
    (hv₀ : (f₀.leading v d).range ≤ t₀.grade v d)
    (hv₀' : (f₀.leading v' d).range ≤ t₀.grade v' d) (X : f.lattice v d) :
    hs.includeGrade v' d (f.reduce v' d t hv'
        ⟨n • X.val, (hf.smul_mem_lattice_iff h₀ d _).mpr X.property⟩) =
      τ₀ d (hs.includeGrade v d (f.reduce v d t hv X)) := by
  rw [← hf.reduce_map hs v' d hv₀' hv', ← hf.reduce_map hs v d hv₀ hv]
  exact h₀.reduce_eq hv₀ hv₀' _ _ (targetMap_smul j n X.val).symm

include hf h₀ in
/-- The restricted grade map computes the reduction of moved vectors. -/
theorem gradeMap_reduce (hs : t₀.Restricts t h) {d : ℚ}
    (hv : (f.leading v d).range ≤ t.grade v d) (hv' : (f.leading v' d).range ≤ t.grade v' d)
    (hv₀ : (f₀.leading v d).range ≤ t₀.grade v d)
    (hv₀' : (f₀.leading v' d).range ≤ t₀.grade v' d) (X : f.lattice v d) :
    hs.gradeMap τ₀ d (f.reduce v d t hv X) =
      f.reduce v' d t hv' ⟨n • X.val, (hf.smul_mem_lattice_iff h₀ d _).mpr X.property⟩ := by
  rw [Transport.Restricts.gradeMap_apply, ← hf.include_reduce_smul h₀ hs hv hv' hv₀ hv₀' X]
  exact hs.project_include v' d _

include hf h₀ in
theorem gradeMap_bijective (hs : t₀.Restricts t h) {d : ℚ}
    (hv : (f.leading v d).range = t.grade v d) (hv' : (f.leading v' d).range = t.grade v' d)
    (hv₀ : (f₀.leading v d).range ≤ t₀.grade v d)
    (hv₀' : (f₀.leading v' d).range ≤ t₀.grade v' d) :
    Function.Bijective (hs.gradeMap τ₀ d) := by
  constructor
  · intro z₁ z₂ he
    obtain ⟨X₁, rfl⟩ := f.reduce_surjective v d t hv z₁
    obtain ⟨X₂, rfl⟩ := f.reduce_surjective v d t hv z₂
    rw [hf.gradeMap_reduce h₀ hs hv.le hv'.le hv₀ hv₀',
      hf.gradeMap_reduce h₀ hs hv.le hv'.le hv₀ hv₀'] at he
    have he' := congrArg (hs.includeGrade v' d) he
    rw [hf.include_reduce_smul h₀ hs hv.le hv'.le hv₀ hv₀',
      hf.include_reduce_smul h₀ hs hv.le hv'.le hv₀ hv₀'] at he'
    exact hs.include_injective v d ((τ₀ d).injective he')
  · intro z'
    obtain ⟨X', rfl⟩ := f.reduce_surjective v' d t hv' z'
    have hX : n⁻¹ • X'.val ∈ f.lattice v d :=
      (hf.smul_mem_lattice_iff h₀ d _).mp (by rw [smul_inv_smul]; exact X'.property)
    refine ⟨f.reduce v d t hv.le ⟨_, hX⟩, ?_⟩
    rw [hf.gradeMap_reduce h₀ hs hv.le hv'.le hv₀ hv₀']
    exact congrArg _ (Subtype.ext (smul_inv_smul n X'.val))

end Chart.Coordinates.Restricts

local notation "Ksep" => SeparableClosure F

/-- The geometric point of the image of a rational point is the image of its
geometric point. -/
theorem affineMap_rationalMap (j : C.G ⟶ C₀.G) (n : rationalPoints C.G) :
    Lie.affineMap C₀.G (Algebra.ofId F Ksep)
        (AffineWeil.sectionsCoeffEquiv F C₀.G (rationalPoints.map j n)) =
      Lie.affineMap C.G (Algebra.ofId F Ksep) (AffineWeil.sectionsCoeffEquiv F C.G n) ≫
        j.hom.hom := by
  rw [AffineWeil.sectionsCoeffEquiv_target]
  simp only [Lie.affineMap_apply, Category.assoc]

/-- Split depth bounds of a geometric Lie vector of the smaller chart are the
split depth bounds of its image in the larger chart. -/
theorem Chart.Restricts.splitBound_iff (hres : C₀.Restricts C h j) (w : ToralPoint D ℚ)
    (d : ℚ) (X : Additive (lieKernel C.G Ksep)) :
    C₀.splitBound w d (Lie.targetMapLinear j Ksep X) ↔ C.splitBound w d X := by
  have hX : Lie.targetMapLinear j Ksep X =
      C₀.expand ((C.expand.symm X).1, insertRoots h (C.expand.symm X).2) := by
    rw [← hres.expand]
    simp
  unfold Chart.splitBound
  rw [hX, LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl ⟨fun hb a => ?_, fun hb a => ?_⟩
  · have hb' := hb (Set.inclusion h a)
    simp only [insertRoots_inclusion] at hb'
    exact hb'
  · by_cases ha : a.val ∈ R
    · have hb' := hb ⟨a.val, ha⟩
      simp only [insertRoots, ha, dite_true]
      exact hb'
    · simp [insertRoots, ha]

/-- The same comparison after the adjoint action of a rational point and of
its image. -/
theorem Chart.Restricts.splitBound_adjoint_iff (hres : C₀.Restricts C h j)
    (w : ToralPoint D ℚ) (d : ℚ) (n : rationalPoints C.G) (X : Additive (lieKernel C.G Ksep)) :
    C₀.splitBound w d (adjoint C₀.G Ksep (Lie.affineMap C₀.G (Algebra.ofId F Ksep)
        (AffineWeil.sectionsCoeffEquiv F C₀.G (rationalPoints.map j n)))
          (Lie.targetMapLinear j Ksep X)) ↔
      C.splitBound w d (adjoint C.G Ksep (Lie.affineMap C.G (Algebra.ofId F Ksep)
        (AffineWeil.sectionsCoeffEquiv F C.G n)) X) := by
  rw [affineMap_rationalMap, ← SplitExistence.targetMapLinear_adjoint, hres.splitBound_iff]

/-- If the image of a rational point carries the split depth bounds of the
larger chart from `v` to `v'`, the point carries those of the smaller chart. -/
theorem Chart.Restricts.carriesBounds (hres : C₀.Restricts C h j) {n : rationalPoints C.G}
    (hc : C₀.Carries v v' (rationalPoints.map j n)) : C.CarriesBounds v v' n := by
  intro d X
  rw [← hres.splitBound_adjoint_iff, hc.bounds, hres.splitBound_iff]

/-- The adjoint action of a rational point undoes that of its inverse. -/
theorem Chart.adjoint_inv_apply (C : Chart R P) (g : rationalPoints C.G)
    (X : Additive (lieKernel C.G Ksep)) :
    adjoint C.G Ksep (Lie.affineMap C.G (Algebra.ofId F Ksep)
        (AffineWeil.sectionsCoeffEquiv F C.G g))
      (adjoint C.G Ksep (Lie.affineMap C.G (Algebra.ofId F Ksep)
        (AffineWeil.sectionsCoeffEquiv F C.G g⁻¹)) X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
    map_one, map_one, Module.End.one_apply]

end Restriction

section Compact

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v v' : ToralPoint D ℚ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {f : C.Coordinates} {M : Residual t v}
  {τ : ∀ d, t.grade v d ≃+ t.grade v' d} {n : rationalPoints C.G}

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

namespace Compact

variable (U : Compact f M) (hl : ∀ d X, n • X ∈ f.lattice v' d ↔ X ∈ f.lattice v d)
  (hw : ∀ d, (f.leading v' d).range = t.grade v' d)
  (hr : ∀ d (X : f.lattice v d),
    f.reduce v' d t (hw d).le ⟨n • X.val, (hl d _).mpr X.property⟩ =
      τ d (f.reduce v d t (U.range_eq d).le X))

include hl in
theorem move_stable (d : ℚ) (g : conjugateSubgroup U.K n) (X : f.lattice v' d) :
    g.val • X.val ∈ f.lattice v' d := by
  have hX : n⁻¹ • X.val ∈ f.lattice v d :=
    (hl d _).mp (by rw [smul_inv_smul]; exact X.property)
  have hg : (n⁻¹ * g.val * n) • (n⁻¹ • X.val) ∈ f.lattice v d :=
    U.stable d (conjugateHom U.K n g) ⟨_, hX⟩
  rw [← conjugate_smul n g.val X.val]
  exact (hl d _).mpr hg

include hr in
theorem move_reduce (d : ℚ) (X : f.lattice v d) (X' : f.lattice v' d)
    (e : n • X.val = X'.val) :
    f.reduce v' d t (hw d).le X' = τ d (f.reduce v d t (U.range_eq d).le X) := by
  obtain rfl : X' = ⟨n • X.val, (hl d _).mpr X.property⟩ := Subtype.ext e.symm
  exact hr d X

include hr in
theorem move_equivariant (d : ℚ) (g : conjugateSubgroup U.K n) (X : f.lattice v' d) :
    f.reduce v' d t (hw d).le ⟨g.val • X.val, U.move_stable hl d g X⟩ =
      τ d (U.red (conjugateHom U.K n g) • (τ d).symm (f.reduce v' d t (hw d).le X)) := by
  have hX : n⁻¹ • X.val ∈ f.lattice v d :=
    (hl d _).mp (by rw [smul_inv_smul]; exact X.property)
  have h₁ := U.move_reduce hl hw hr d ⟨_, hX⟩ X (smul_inv_smul n X.val)
  have h₂ := U.move_reduce hl hw hr d
    ⟨(conjugateHom U.K n g).val • n⁻¹ • X.val, U.stable d (conjugateHom U.K n g) ⟨_, hX⟩⟩
    ⟨g.val • X.val, U.move_stable hl d g X⟩ (conjugate_smul n g.val X.val)
  rw [h₂, h₁, AddEquiv.symm_apply_apply]
  exact congrArg (τ d) (U.equivariant d (conjugateHom U.K n g) ⟨_, hX⟩)

/-- Conjugate a compact realization by a rational point that moves the
lattices from `v` to `v'` and whose action on reductions is given by `τ`.
The finite group is unchanged and acts on the target grades through `τ`. -/
def move : Compact f (M.transport τ) where
  K := conjugateSubgroup U.K n
  isOpen := isOpen_conjugateSubgroup U.isOpen n
  isCompact := isCompact_conjugateSubgroup U.isCompact n
  red := U.red.comp (conjugateHom U.K n)
  onto := U.onto.comp (conjugateHom_surjective U.K n)
  kerOpen := isOpen_conjugate_ker_map U.red U.kerOpen n
  range_eq := hw
  stable d g X := U.move_stable hl d g X
  equivariant d g X := U.move_equivariant hl hw hr d g X

theorem mem_move (g : rationalPoints C.G) :
    g ∈ (U.move hl hw hr).K ↔ n⁻¹ * g * n ∈ U.K := Iff.rfl

end Compact
end Compact

section Inherited

variable {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v v' : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v}
  {τ : ∀ d, t.grade v d ≃+ t.grade v' d} {τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d}
  {n : rationalPoints Y.C.G}

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt' : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg' [LocallyOfFiniteType G.X.hom] :
    IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

namespace Inherited.At

/-- For a rational point carrying the split depth bounds from `v` to `v'`,
conjugation identifies the full fixer of `v'` with the full fixer of `v`. -/
theorem conj_mem_iff (U : Y.At Z) (hn : Y.C.CarriesBounds v v' n) (g : rationalPoints Y.C.G) :
    n⁻¹ * g * n ∈ U.compact.K ↔ Y.C.Fixes v' g := by
  have hv (a b : rationalPoints Y.C.G) :
      valuationHeight Y.C.G (a * b) = valuationHeight Y.C.G a + valuationHeight Y.C.G b := by
    unfold valuationHeight
    rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add, add_comm]
  rw [mul_assoc, U.coset_iff hn, hv, add_eq_right, and_comm]
  refine and_congr Iff.rfl ?_
  unfold Chart.CarriesBounds
  simp only [map_mul, Module.End.mul_apply]
  constructor
  · intro H d X
    have h₁ := H d (adjoint Y.C.G (SeparableClosure F) (Lie.affineMap Y.C.G
      (Algebra.ofId F (SeparableClosure F)) (AffineWeil.sectionsCoeffEquiv F Y.C.G n⁻¹)) X)
    rw [Chart.adjoint_inv_apply] at h₁
    rw [h₁, ← hn d, Chart.adjoint_inv_apply]
  · intro H d X
    rw [H d, hn d X]

/-- The full fixer of the target position, obtained by conjugating the full
fixer of `v` by a rational point that carries the split depth bounds and moves
the lattices with reductions given by `τ`. -/
def move (U : Y.At Z) (hn : Y.C.CarriesBounds v v' n)
    (hl : ∀ d X, n • X ∈ Y.f.lattice v' d ↔ X ∈ Y.f.lattice v d)
    (hw : ∀ d, (Y.f.leading v' d).range = t.grade v' d)
    (hr : ∀ d (X : Y.f.lattice v d),
      Y.f.reduce v' d t (hw d).le ⟨n • X.val, (hl d _).mpr X.property⟩ =
        τ d (Y.f.reduce v d t (U.compact.range_eq d).le X)) :
    Y.At (Z.transport τ) where
  compact := U.compact.move hl hw hr
  full g := U.conj_mem_iff hn g

variable {U : Y.At Z} {U₀ : Y₀.At Z₀} (i : U.Inclusion U₀) (hn : Y.C.CarriesBounds v v' n)
  (hl : ∀ d X, n • X ∈ Y.f.lattice v' d ↔ X ∈ Y.f.lattice v d)
  (hw : ∀ d, (Y.f.leading v' d).range = t.grade v' d)
  (hr : ∀ d (X : Y.f.lattice v d),
    Y.f.reduce v' d t (hw d).le ⟨n • X.val, (hl d _).mpr X.property⟩ =
      τ d (Y.f.reduce v d t (U.compact.range_eq d).le X))
  (h₀ : Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀)

/-- The moved compact is included in the conjugate of the enclosing full
fixer. -/
def Inclusion.move : (U.move hn hl hw hr).Inclusion (U₀.conjugate h₀) where
  sub := i.sub
  transport := i.transport
  j := i.j
  restricts := i.restricts
  mem g hg := by
    show (rationalPoints.map i.j n)⁻¹ * rationalPoints.map i.j g *
      rationalPoints.map i.j n ∈ U₀.compact.K
    rw [← map_inv, ← map_mul, ← map_mul]
    exact i.mem _ hg

/-- The permutation of the enclosing grade at `v'` induced by an element of the
moved compact is the permutation at `v` induced by its conjugate, carried
along the enclosing grade maps. -/
theorem Inclusion.move_action (d : ℚ) (g : rationalPoints Y.C.G)
    (hg : g ∈ (U.move hn hl hw hr).compact.K) :
    (i.move hn hl hw hr h₀).action d ⟨g, hg⟩ =
      (τ₀ d).toEquiv.permCongr (i.action d ⟨n⁻¹ * g * n, hg⟩) := by
  have hm : conjugateHom U₀.compact.K (rationalPoints.map i.j n)
      ((i.move hn hl hw hr h₀).map ⟨g, hg⟩) = i.map ⟨n⁻¹ * g * n, hg⟩ := by
    apply Subtype.ext
    show (rationalPoints.map i.j n)⁻¹ * rationalPoints.map i.j g *
      rationalPoints.map i.j n = rationalPoints.map i.j (n⁻¹ * g * n)
    rw [map_mul, map_mul, map_inv]
  refine Equiv.ext fun z => ?_
  rw [Equiv.permCongr_apply]
  show τ₀ d ((U₀.compact.red (conjugateHom U₀.compact.K (rationalPoints.map i.j n)
      ((i.move hn hl hw hr h₀).map ⟨g, hg⟩)) : Z₀.H) • (τ₀ d).symm z) = _
  rw [hm]
  rfl

end Inherited.At
end Inherited

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [ν.IsHaarMeasure] [ν.InnerRegular]

/-- Conjugation by an element of an open subgroup of mass one preserves a Haar
measure. -/
theorem measure_conjugate_preimage (K : Subgroup G) (ho : IsOpen (K : Set G))
    (hm : ν (K : Set G) = 1) {n : G} (hn : n ∈ K) (s : Set G) :
    ν ((fun g => n⁻¹ * g * n) ⁻¹' s) = ν s := by
  have he : (fun x => x * n) ⁻¹' (K : Set G) = (K : Set G) := by
    ext x
    exact K.mul_mem_cancel_right hn
  have hright : ν.map (· * n) = ν := by
    have h := Measure.map_right_mul_eq_modularCharacterFun_smul ν n
    have h' := congrArg (fun ν : Measure G => ν (K : Set G)) h
    rw [Measure.map_apply (measurable_id'.mul_const n) ho.measurableSet, he, hm,
      Measure.smul_apply, hm] at h'
    have hmod : Measure.modularCharacterFun n = 1 := by simpa using h'.symm
    rw [h, hmod, one_smul]
  have hmap : ν.map (fun g => n⁻¹ * g * n) = ν := by
    have h : (ν.map (n⁻¹ * ·)).map (· * n) = ν.map ((· * n) ∘ (n⁻¹ * ·)) :=
      Measure.map_map (measurable_id'.mul_const n) (measurable_id'.const_mul n⁻¹)
    rw [map_mul_left_eq_self, hright] at h
    exact h.symm
  let φ : G ≃ᵐ G :=
    ((Homeomorph.mulLeft n⁻¹).trans (Homeomorph.mulRight n)).toMeasurableEquiv
  have hφ : ν.map φ s = ν (φ ⁻¹' s) := MeasurableEquiv.map_apply φ s
  change ν.map (fun g => n⁻¹ * g * n) s = ν ((fun g => n⁻¹ * g * n) ⁻¹' s) at hφ
  rw [← hφ, hmap]

end Haar

section Mass

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v v' : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v}
  {τ : ∀ d, t.grade v d ≃+ t.grade v' d} {τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d}
  {n : rationalPoints Y.C.G} {U : Y.At Z} {U₀ : Y₀.At Z₀}

private local instance pt'' : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms'' : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs'' : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg'' : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G
private local instance lc'' : LocallyCompactSpace (rationalPoints Y.C.G) :=
  rationalPoint_locallyCompactSpace F Y.C.G

namespace Inherited.Parabolic

/-- Substituting `n x n⁻¹` for `x`, the translated joint law at `v` is the
joint law of the moved compact at `v'`, with the permutation carried along the
enclosing grade maps. -/
theorem translatedMass_eq_outerMass (J : Y.Parabolic T q) (i : U.Inclusion U₀)
    (hn : n ∈ Y.base.model.integralPoints) (hb : Y.C.CarriesBounds v v' n)
    (hl : ∀ d X, n • X ∈ Y.f.lattice v' d ↔ X ∈ Y.f.lattice v d)
    (hw : ∀ d, (Y.f.leading v' d).range = t.grade v' d)
    (hr : ∀ d (X : Y.f.lattice v d),
      Y.f.reduce v' d t (hw d).le ⟨n • X.val, (hl d _).mpr X.property⟩ =
        τ d (Y.f.reduce v d t (U.compact.range_eq d).le X))
    (h₀ : Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀)
    (d : ℚ) (H : t.flat e T) (σ : Equiv.Perm (t₀.grade v d)) :
    J.translatedMass U i d n H σ =
      J.outerMass (U.move hb hl hw hr) (i.move hb hl hw hr h₀) d H
        ((τ₀ d).toEquiv.permCongr σ) := by
  have : SecondCountableTopology (rationalPoints Y.C.G) :=
    rationalPoint_secondCountableTopology F Y.C.G
  have : (RationalLie.groupHaar Y.base.model).InnerRegular := by
    unfold RationalLie.groupHaar
    infer_instance
  have hc (s : Set (rationalPoints Y.C.G)) :
      (RationalLie.groupHaar Y.base.model).real ((fun g => n⁻¹ * g * n) ⁻¹' s) =
        (RationalLie.groupHaar Y.base.model).real s := by
    rw [measureReal_def, measureReal_def,
      measure_conjugate_preimage _ Y.base.model.integralPoints
        Y.base.model.isOpen_integralPoints_localField (RationalLie.groupHaar_self _) hn]
  unfold translatedMass outerMass LocalParabolic.jointHeightMass
  congr 1
  · rw [← hc]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hh : J.Q.height (n * (n⁻¹ * g * n)) = J.Q.height (1 * g) := by
      rw [one_mul, show n * (n⁻¹ * g * n) = g * n by group,
        J.Q.height_mul_of_mem_integralPoints g hn]
    constructor
    · rintro ⟨hg, hH, hσ⟩
      refine ⟨hg, hh ▸ hH, ?_⟩
      rw [Inherited.At.Inclusion.move_action, hσ]
    · rintro ⟨hg, hH, hσ⟩
      refine ⟨hg, hh ▸ hH, ?_⟩
      rw [Inherited.At.Inclusion.move_action] at hσ
      exact (Equiv.permCongr (τ₀ d).toEquiv).injective hσ
  · exact (hc _).symm

end Inherited.Parabolic

namespace Inherited.At.Inclusion

variable (i : U.Inclusion U₀) (hf : Y₀.f.Restricts Y.f i.sub i.j)
  (h₀ : Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀) (hv' : t.Position v')

include hf h₀ hv' in
theorem moveBijective (d : ℚ) : Function.Bijective (i.transport.gradeMap τ₀ d) :=
  hf.gradeMap_bijective h₀ i.transport (U.compact.range_eq d)
    (Y.realizes.leading_range d hv' Y.f) (U₀.compact.range_eq d).le
    (h₀.range_eq (U₀.compact.range_eq d)).le

/-- The full fixer of `v'` obtained by conjugating the full fixer of `v` by
`n`, whose finite group acts on the grades at `v'` through the restricted grade
maps. -/
def target : Y.At (Z.transport (i.transport.gradeMove τ₀ (i.moveBijective hf h₀ hv'))) :=
  U.move (i.restricts.carriesBounds h₀.carries) (fun d X => hf.smul_mem_lattice_iff h₀ d X)
    (fun d => Y.realizes.leading_range d hv' Y.f)
    (fun d X => (hf.gradeMap_reduce h₀ i.transport (U.compact.range_eq d).le
      (Y.realizes.leading_range d hv' Y.f).le (U₀.compact.range_eq d).le
      (h₀.range_eq (U₀.compact.range_eq d)).le X).symm)

/-- The inclusion of the moved compact in the conjugate enclosing full fixer. -/
def targetInclusion : (i.target hf h₀ hv').Inclusion (U₀.conjugate h₀) :=
  i.move _ _ _ _ h₀

end Inherited.At.Inclusion

theorem Inherited.Parabolic.translatedMass_eq_target (J : Y.Parabolic T q)
    (i : U.Inclusion U₀) (hn : n ∈ Y.base.model.integralPoints)
    (hf : Y₀.f.Restricts Y.f i.sub i.j)
    (h₀ : Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀) (hv' : t.Position v')
    (d : ℚ) (H : t.flat e T) (σ : Equiv.Perm (t₀.grade v d)) :
    J.translatedMass U i d n H σ =
      J.outerMass (i.target hf h₀ hv') (i.targetInclusion hf h₀ hv') d H
        ((τ₀ d).toEquiv.permCongr σ) :=
  J.translatedMass_eq_outerMass i hn _ _ _ _ h₀ d H σ

end Mass

/-- The translated joint law is field independent once the joint law
retaining the permutation of an enclosing grade is field independent at every
position. -/
theorem translatedLaw_of_heightLaw (hH : HeightLawStatement.{i,x,y,r,u,u',w}) :
    TranslatedLawStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t v₀ v v' d N
    hgood hrank he₀ hp₀₀ hp₀ hp₀' hfin₀ he hp₀t hp hp' hfin Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' U U' i i'
    hf hf' J J' τ₀ n n' hn hn' hg hg' H σ
  rw [J.translatedMass_eq_target i hn hf hg hp', J'.translatedMass_eq_target i' hn' hf' hg' hp']
  exact ((hH hgood hrank he hp₀t hp' (finiteGrade t v' d) (i.target hf hg hp')
    (i'.target hf' hg' hp')).2 J J').2.1 (i.targetInclusion hf hg hp')
    (i'.targetInclusion hf' hg' hp') he₀ hp₀₀ hp₀' (finiteGrade t₀ v' d) H _

end Langlands.Endoscopy.Weighted.Facet
