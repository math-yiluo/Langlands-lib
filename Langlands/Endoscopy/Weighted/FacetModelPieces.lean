import Langlands.Endoscopy.Weighted.FacetModel
import Langlands.Endoscopy.Weighted.FacetDescent
import Langlands.Endoscopy.Weighted.FacetFixer

/-! # Full fixers, their topology and common residual reductions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

theorem valuationHeight_mul {G : GroupScheme (Spec (CommRingCat.of F))}
    (g h : rationalPoints G) :
    valuationHeight G (g * h) = valuationHeight G g + valuationHeight G h := by
  ext χ
  simp [valuationHeight]
  ring

theorem valuationHeight_one {G : GroupScheme (Spec (CommRingCat.of F))} :
    valuationHeight G (1 : rationalPoints G) = 0 := by
  ext χ
  simp [valuationHeight]

theorem valuationHeight_inv {G : GroupScheme (Spec (CommRingCat.of F))}
    (g : rationalPoints G) : valuationHeight G g⁻¹ = -valuationHeight G g := by
  have h := valuationHeight_mul g⁻¹ g
  rw [inv_mul_cancel, valuationHeight_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

namespace Chart

/-- The adjoint action of rational points on the geometric Lie algebra,
through the coefficient point and the inclusion of `F` in its separable
closure. This is the action appearing in `Chart.Fixes`. -/
def geometricAdjoint (C : Chart R P) :
    rationalPoints C.G →* Module.End Ω (Additive (lieKernel C.G Ω)) :=
  (adjoint C.G Ω).comp ((Lie.affineMap C.G (Algebra.ofId F Ω)).comp
    (AffineWeil.sectionsCoeffEquiv F C.G).toMonoidHom)

theorem fixes_iff (C : Chart R P) (v : ToralPoint D ℚ) (g : rationalPoints C.G) :
    C.Fixes v g ↔ valuationHeight C.G g = 0 ∧
      ∀ d X, C.splitBound v d (C.geometricAdjoint g X) ↔ C.splitBound v d X := Iff.rfl

/-- The full fixer of a position: the rational points of valuation height
zero preserving every geometric split bound at that position. -/
def fixer (C : Chart R P) (v : ToralPoint D ℚ) : Subgroup (rationalPoints C.G) where
  carrier := {g | C.Fixes v g}
  one_mem' := by
    refine (C.fixes_iff v 1).mpr ⟨valuationHeight_one, fun d X => ?_⟩
    rw [map_one, Module.End.one_apply]
  mul_mem' := by
    intro g h hg hh
    rw [Set.mem_ofPred_eq, fixes_iff] at hg hh ⊢
    refine ⟨by rw [valuationHeight_mul, hg.1, hh.1, add_zero], fun d X => ?_⟩
    rw [map_mul, Module.End.mul_apply]
    exact (hg.2 d _).trans (hh.2 d X)
  inv_mem' := by
    intro g hg
    rw [Set.mem_ofPred_eq, fixes_iff] at hg ⊢
    refine ⟨by rw [valuationHeight_inv, hg.1, neg_zero], fun d X => ?_⟩
    rw [← hg.2 d, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]

theorem mem_fixer (C : Chart R P) (v : ToralPoint D ℚ) (g : rationalPoints C.G) :
    g ∈ C.fixer v ↔ C.Fixes v g := Iff.rfl

/-- Extension of scalars intertwines the rational and geometric adjoint actions. -/
theorem extend_smul (C : Chart R P) (g : rationalPoints C.G) (X : RationalLie.Space C.G) :
    (GeometricLie.extend Ω C.G (g • X)).val = C.geometricAdjoint g (GeometricLie.extend Ω C.G X).val :=
  adjoint_naturality C.G (Algebra.ofId F Ω) _ X

/-- The full fixer preserves each coordinate lattice. -/
theorem Coordinates.smul_mem_lattice {C : Chart R P} (f : C.Coordinates) {v : ToralPoint D ℚ}
    {g : rationalPoints C.G} (hg : g ∈ C.fixer v) {d : ℚ} {X : RationalLie.Space C.G}
    (hX : X ∈ f.lattice v d) : g • X ∈ f.lattice v d := by
  rw [← f.splitBound_iff, extend_smul]
  exact ((C.fixes_iff v g).mp hg).2 d _ |>.mpr ((f.splitBound_iff v d X).mpr hX)

end Chart

local instance fixerTopology (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

variable {t : Transport R k} {v : ToralPoint D ℚ}

/-- A reduction of the full fixer onto a common residual group: a surjective
homomorphism with open kernel under which the leading terms of lattice
vectors in the common grade transform through the residual action. -/
structure Chart.Coordinates.Reduction {C : Chart R P} (f : C.Coordinates) (M : Residual t v) where
  red : C.fixer v →* M.H
  onto : Function.Surjective red
  kerOpen : IsOpen (red.ker.map (C.fixer v).subtype : Set (rationalPoints C.G))
  equivariant (d : ℚ) (g : C.fixer v) (X Y : f.lattice v d) : Y.val = g.val • X.val →
    ∀ (hX : f.leading v d X ∈ t.grade v d) (hY : f.leading v d Y ∈ t.grade v d),
      (⟨f.leading v d Y, hY⟩ : t.grade v d) = red g • ⟨f.leading v d X, hX⟩

/-- Leading terms in the common grade of rational lattice points on the
geometric orbit of a toral vector of strictly greater depth are nilpotent
in the reductive realization. -/
def Chart.Coordinates.NilpotentLeading {C : Chart R P} (f : C.Coordinates) {M : Residual t v}
    (L : M.Grading) : Prop :=
  ∀ (d : ℚ) (X : ToralPoint D B.tameField), (∀ χ, (d : WithTop ℚ) < P.graded.val (X χ)) →
    ∀ (y : f.lattice v d) (hy : f.leading v d y ∈ t.grade v d), C.OnOrbit X y.val →
      L.Nilpotent d ⟨f.leading v d y, hy⟩

/-- Full fixers are open and compact in the topology of rational points. -/
def FixerTopologyStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    IsOpen (C.fixer v : Set (rationalPoints C.G)) ∧ IsCompact (C.fixer v : Set (rationalPoints C.G))

/-- Both full fixers reduce onto one finite residual group acting on the
common grades. -/
def CommonReductionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    ∀ (f : C.Coordinates) (b : E.Coordinates),
      ∃ M : Residual t v, Nonempty (f.Reduction M) ∧ Nonempty (b.Reduction M)

/-- At positions with tame root values, both full fixers reduce onto the
rational points of the fixed group of a cyclic grading of a reductive group
over the residue field, which realizes the common grades and detects
nilpotence of leading terms on both sides. -/
def TameReductionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (b : E.Coordinates),
      ∃ (M : Residual t v) (L : M.Grading), Nonempty (f.Reduction M) ∧
        Nonempty (b.Reduction M) ∧ f.NilpotentLeading L ∧ b.NilpotentLeading L ∧
        ((∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom S.toGrp.X.hom)
          (s : S.toGrp ⟶ C.G), IsMaximalSplitTorus s ∧
          ∀ z : GeometricLie.Points (SeparableClosure F) S.toGrp,
            ∃ a, z ≫ s.hom.hom = C.point a) → L.Split)

namespace Chart.Coordinates.Reduction

variable {C : Chart R P} {f : C.Coordinates} {M : Residual t v}

/-- A reduction of an open compact full fixer with the exact descent range
is a full compact reduction. -/
def toCompact (U : f.Reduction M) (ho : IsOpen (C.fixer v : Set (rationalPoints C.G)))
    (hc : IsCompact (C.fixer v : Set (rationalPoints C.G)))
    (hr : ∀ d, (f.leading v d).range = t.grade v d) : Compact f M where
  K := C.fixer v
  isOpen := ho
  isCompact := hc
  red := U.red
  onto := U.onto
  kerOpen := U.kerOpen
  range_eq := hr
  stable _ g X := f.smul_mem_lattice g.property X.property
  equivariant d g X := U.equivariant d g X ⟨_, f.smul_mem_lattice g.property X.property⟩ rfl _ _

theorem toCompact_full (U : f.Reduction M) (ho : IsOpen (C.fixer v : Set (rationalPoints C.G)))
    (hc : IsCompact (C.fixer v : Set (rationalPoints C.G)))
    (hr : ∀ d, (f.leading v d).range = t.grade v d) : (U.toCompact ho hc hr).Full :=
  fun _ => Iff.rfl

theorem toCompact_nilpotentSupport (U : f.Reduction M)
    (ho : IsOpen (C.fixer v : Set (rationalPoints C.G)))
    (hc : IsCompact (C.fixer v : Set (rationalPoints C.G)))
    (hr : ∀ d, (f.leading v d).range = t.grade v d) {L : M.Grading} (hL : f.NilpotentLeading L) :
    (U.toCompact ho hc hr).NilpotentSupport L :=
  fun d X hlt y hy => hL d X hlt y _ hy

end Chart.Coordinates.Reduction

/-- The common model follows from the descent range, the topology of full
fixers and the common residual reductions. -/
theorem commonModel_of_pieces (hF : FixedGradeStatement.{i,x,y,r,u})
    (hF' : FixedGradeStatement.{i,x,y,r,u'}) (hL : LiftGradeStatement.{i,x,y,r,u})
    (hL' : LiftGradeStatement.{i,x,y,r,u'}) (hT : FixerTopologyStatement.{i,x,y,r,u})
    (hT' : FixerTopologyStatement.{i,x,y,r,u'}) (hR : CommonReductionStatement.{i,x,y,r,u,u'})
    (hG : TameReductionStatement.{i,x,y,r,u,u'}) : CommonModelStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv f b
  have rf : ∀ d, (f.leading v d).range = t.grade v d :=
    fun d => le_antisymm (hF htC f v d hv) (hL htC f v d hv)
  have rb : ∀ d, (b.leading v d).range = t.grade v d :=
    fun d => le_antisymm (hF' htE b v d hv) (hL' htE b v d hv)
  obtain ⟨oC, cC⟩ := hT hp hr hC htC hv
  obtain ⟨oE, cE⟩ := hT' hp hr hE htE hv
  by_cases ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den
  · obtain ⟨M, L, ⟨U⟩, ⟨V⟩, hU, hV, hs⟩ := hG hp hr hC hE htC htE hv ht f b
    exact ⟨{ M := M
             left := U.toCompact oC cC rf
             right := V.toCompact oE cE rb
             full := U.toCompact_full oC cC rf
             full' := V.toCompact_full oE cE rb
             graded := fun _ => ⟨L, U.toCompact_nilpotentSupport oC cC rf hU,
               V.toCompact_nilpotentSupport oE cE rb hV, hs⟩ }⟩
  · obtain ⟨M, ⟨U⟩, ⟨V⟩⟩ := hR hp hr hC hE htC htE hv f b
    exact ⟨{ M := M
             left := U.toCompact oC cC rf
             right := V.toCompact oE cE rb
             full := U.toCompact_full oC cC rf
             full' := V.toCompact_full oE cE rb
             graded := fun h => absurd h ht }⟩

end Langlands.Endoscopy.Weighted.Facet
