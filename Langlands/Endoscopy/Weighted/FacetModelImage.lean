import Langlands.Endoscopy.Weighted.FacetModelPieces

/-! # The common residual group as an image of the full fixers

The full fixer acts on the common grades through leading terms. Its image in
the permutations of all common grades is the residual group. The module
states that the kernel of this action is open (`KernelOpenStatement`) and
that two full fixers have the same image (`CommonImageStatement`), and
derives `CommonReductionStatement` from them (`commonReduction_of_pieces`). -/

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

local instance imageTopology (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

theorem rationalAdjoint_zero {C : Chart R P} (g : rationalPoints C.G) :
    g • (0 : RationalLie.Space C.G) = 0 :=
  map_zero (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g))

theorem rationalAdjoint_add {C : Chart R P} (g : rationalPoints C.G) (X Y : RationalLie.Space C.G) :
    g • (X + Y) = g • X + g • Y :=
  map_add (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) X Y

private theorem exists_pos_gap {J : Type*} [Finite J] (c : J → ℚ) (w : J → WithTop ℚ)
    (h : ∀ i, (c i : WithTop ℚ) < w i) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ i, ((c i + δ : ℚ) : WithTop ℚ) ≤ w i := by
  classical
  have hg : ∀ i, ∃ ε : ℚ, 0 < ε ∧ ((c i + ε : ℚ) : WithTop ℚ) ≤ w i := by
    intro i
    by_cases ht : w i = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
      have hcs : c i < s := WithTop.coe_lt_coe.mp (hs ▸ h i)
      refine ⟨s - c i, sub_pos.mpr hcs, ?_⟩
      rw [← hs]
      exact WithTop.coe_le_coe.mpr (by linarith)
  choose ε hε hle using hg
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · let _ := Fintype.ofFinite J
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ε,
      (Finset.lt_inf'_iff _).mpr fun i _ => hε i, fun i => le_trans ?_ (hle i)⟩
    exact WithTop.coe_le_coe.mpr (by
      have := Finset.inf'_le ε (Finset.mem_univ i)
      linarith)

namespace Chart.Coordinates

variable {C : Chart R P} (f : C.Coordinates)

/-- A vector with strict bounds satisfies the bounds of a strictly deeper lattice. -/
theorem exists_lattice_of_mem_strict {v : ToralPoint D ℚ} {d : ℚ} {X : RationalLie.Space C.G}
    (hX : X ∈ f.strict v d) : ∃ δ : ℚ, 0 < δ ∧ X ∈ f.lattice v (d + δ) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := D.X)
  obtain ⟨h₁, h₂⟩ := (f.mem_strict v d X).mp hX
  obtain ⟨δ, hδ, hle⟩ := exists_pos_gap (J := S ⊕ R)
    (Sum.elim (fun _ => d) (fun a => rootDepth v d a))
    (Sum.elim (fun χ => P.graded.val ((f.coords X).1 χ.val))
      (fun a => P.graded.val ((f.coords X).2 a)))
    (by rintro (χ | a); exacts [h₁ _, h₂ a])
  refine ⟨δ, hδ, (f.mem_lattice v (d + δ) X).mpr ⟨fun χ => ?_, fun a => ?_⟩⟩
  · have hmem : ∀ χ ∈ Submodule.span ℤ (S : Set D.X),
        (f.coords X).1 χ ∈ P.graded.piece (d + δ) := by
      intro χ hχ
      induction hχ using Submodule.span_induction with
      | mem χ hχ => exact (P.graded.mem_piece _ _).mpr (hle (Sum.inl ⟨χ, hχ⟩))
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul n x _ hx => rw [map_zsmul]; exact zsmul_mem hx n
    exact (P.graded.mem_piece _ _).mp (hmem χ (hS ▸ Submodule.mem_top))
  · have e : rootDepth v (d + δ) a = rootDepth v d a + δ := by unfold rootDepth; ring
    rw [e]
    exact hle (Sum.inr a)

theorem lattice_add_le_strict {v : ToralPoint D ℚ} {d δ : ℚ} (hδ : 0 < δ) :
    f.lattice v (d + δ) ≤ f.strict v d := by
  intro X hX
  obtain ⟨h₁, h₂⟩ := (f.mem_lattice v (d + δ) X).mp hX
  refine (f.mem_strict v d X).mpr ⟨fun χ => lt_of_lt_of_le ?_ (h₁ χ),
    fun a => lt_of_lt_of_le ?_ (h₂ a)⟩
  · exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right d hδ)
  · exact WithTop.coe_lt_coe.mpr (by unfold rootDepth; linarith)

/-- The full fixer preserves each strict lattice. -/
theorem smul_mem_strict {v : ToralPoint D ℚ} {g : rationalPoints C.G} (hg : g ∈ C.fixer v)
    {d : ℚ} {X : RationalLie.Space C.G} (hX : X ∈ f.strict v d) : g • X ∈ f.strict v d := by
  obtain ⟨δ, hδ, hX'⟩ := f.exists_lattice_of_mem_strict hX
  exact f.lattice_add_le_strict hδ (f.smul_mem_lattice hg hX')

variable {v : ToralPoint D ℚ}

/-- The action of an element of the full fixer on a coordinate lattice. -/
def latticeAct (g : C.fixer v) (d : ℚ) : f.lattice v d →+ f.lattice v d where
  toFun X := ⟨g.val • X.val, f.smul_mem_lattice g.property X.property⟩
  map_zero' := Subtype.ext (rationalAdjoint_zero g.val)
  map_add' X Y := Subtype.ext (rationalAdjoint_add g.val X.val Y.val)

@[simp] theorem latticeAct_val (g : C.fixer v) (d : ℚ) (X : f.lattice v d) :
    (f.latticeAct g d X).val = g.val • X.val := rfl

variable {t : Transport R k} (hr : ∀ d, (f.leading v d).range = t.grade v d)

theorem reduce_latticeAct_eq (g : C.fixer v) {d : ℚ} {X X' : f.lattice v d}
    (h : f.reduce v d t (hr d).le X = f.reduce v d t (hr d).le X') :
    f.reduce v d t (hr d).le (f.latticeAct g d X) =
      f.reduce v d t (hr d).le (f.latticeAct g d X') := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, f.reduce_zero_iff]
  have hs : (X - X').val ∈ f.strict v d :=
    (f.reduce_zero_iff v d t (hr d).le _).mp (by rw [map_sub, h, sub_self])
  exact f.smul_mem_strict g.property hs

/-- The induced action on the common grade, through any lattice lift. -/
def gradeAct (g : C.fixer v) (d : ℚ) (z : t.grade v d) : t.grade v d :=
  f.reduce v d t (hr d).le
    (f.latticeAct g d (Function.surjInv (f.reduce_surjective v d t (hr d)) z))

theorem gradeAct_reduce (g : C.fixer v) {d : ℚ} (X : f.lattice v d) :
    f.gradeAct hr g d (f.reduce v d t (hr d).le X) = f.reduce v d t (hr d).le (f.latticeAct g d X) :=
  f.reduce_latticeAct_eq hr g (Function.surjInv_eq _ _)

/-- The full fixer acts additively on every common grade. -/
@[instance_reducible]
def gradeAction (d : ℚ) : DistribMulAction (C.fixer v) (t.grade v d) where
  smul g z := f.gradeAct hr g d z
  one_smul z := by
    obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hr d) z
    change f.gradeAct hr 1 d _ = _
    rw [gradeAct_reduce]
    exact congrArg _ (Subtype.ext (one_smul _ X.val))
  mul_smul g h z := by
    obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hr d) z
    change f.gradeAct hr (g * h) d _ = f.gradeAct hr g d (f.gradeAct hr h d _)
    rw [gradeAct_reduce, gradeAct_reduce, gradeAct_reduce]
    exact congrArg _ (Subtype.ext (mul_smul g.val h.val X.val))
  smul_zero g := by
    change f.gradeAct hr g d 0 = 0
    rw [← map_zero (f.reduce v d t (hr d).le), gradeAct_reduce, map_zero, map_zero]
  smul_add g z w := by
    obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hr d) z
    obtain ⟨Y, rfl⟩ := f.reduce_surjective v d t (hr d) w
    change f.gradeAct hr g d _ = f.gradeAct hr g d _ + f.gradeAct hr g d _
    rw [← map_add, gradeAct_reduce, gradeAct_reduce, gradeAct_reduce, map_add, map_add]

/-- The permutations of all common grades induced by the full fixer. -/
def gradePerm : C.fixer v →* ((d : ℚ) → Equiv.Perm (t.grade v d)) :=
  MonoidHom.pi fun d => @MulAction.toPermHom (C.fixer v) (t.grade v d) _
    (f.gradeAction hr d).toMulAction

theorem gradePerm_apply (g : C.fixer v) (d : ℚ) (z : t.grade v d) :
    f.gradePerm hr g d z = f.gradeAct hr g d z := rfl

theorem gradePerm_reduce (g : C.fixer v) {d : ℚ} (X : f.lattice v d) :
    f.gradePerm hr g d (f.reduce v d t (hr d).le X) =
      f.reduce v d t (hr d).le (f.latticeAct g d X) :=
  f.gradeAct_reduce hr g X

theorem gradePerm_eq_one_iff (g : C.fixer v) : f.gradePerm hr g = 1 ↔
    ∀ (d : ℚ) (X Y : f.lattice v d), Y.val = g.val • X.val → f.leading v d Y = f.leading v d X := by
  constructor
  · intro h d X Y hY
    have hY' : Y = f.latticeAct g d X := Subtype.ext hY
    have := f.gradePerm_reduce hr g X
    rw [h, ← hY'] at this
    exact congrArg Subtype.val this.symm
  · intro h
    funext d
    apply Equiv.ext
    intro z
    obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hr d) z
    rw [f.gradePerm_reduce hr g X]
    exact Subtype.ext (h d X _ rfl)

theorem gradePerm_add (g : C.fixer v) (d : ℚ) (z w : t.grade v d) :
    f.gradePerm hr g d (z + w) = f.gradePerm hr g d z + f.gradePerm hr g d w :=
  (f.gradeAction hr d).smul_add g z w

/-- The kernel of the induced permutations, as a set of rational points. -/
theorem gradePerm_ker_eq :
    ((f.gradePerm hr).ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) =
      {g | C.Fixes v g ∧ ∀ (d : ℚ) (X Y : f.lattice v d), Y.val = g • X.val →
        f.leading v d Y = f.leading v d X} := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(C.mem_fixer v x.val).mp x.property,
      (f.gradePerm_eq_one_iff hr x).mp (MonoidHom.mem_ker.mp hx)⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, (C.mem_fixer v g).mpr hg⟩,
      MonoidHom.mem_ker.mpr ((f.gradePerm_eq_one_iff hr _).mpr h), rfl⟩

/-- A compact full fixer with open kernel on the common grades induces a
finite group of permutations of the common grades. -/
theorem finite_gradePerm_range (hc : IsCompact (C.fixer v : Set (rationalPoints C.G)))
    (hk : IsOpen {g : rationalPoints C.G | C.Fixes v g ∧ ∀ (d : ℚ) (X Y : f.lattice v d),
      Y.val = g • X.val → f.leading v d Y = f.leading v d X}) :
    Finite (f.gradePerm hr).range := by
  have : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  have : CompactSpace (C.fixer v) := isCompact_iff_compactSpace.mp hc
  have hopen : IsOpen ((f.gradePerm hr).ker : Set (C.fixer v)) := by
    have e : ((f.gradePerm hr).ker : Set (C.fixer v)) =
        Subtype.val ⁻¹' ((f.gradePerm hr).ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) := by
      ext g
      constructor
      · intro hg
        exact ⟨g, hg, rfl⟩
      · rintro ⟨x, hx, e⟩
        rwa [show x = g from Subtype.ext e] at hx
    rw [e, f.gradePerm_ker_eq hr]
    exact hk.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ hopen
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (f.gradePerm hr)).toEquiv

end Chart.Coordinates

namespace Residual

variable {t : Transport R k} {v : ToralPoint D ℚ}

/-- A finite group of additive permutations of the common grades acts on
each grade through evaluation. -/
@[instance_reducible]
def permAction (H₀ : Subgroup ((d : ℚ) → Equiv.Perm (t.grade v d)))
    (hadd : ∀ h ∈ H₀, ∀ (d : ℚ) (z w : t.grade v d), h d (z + w) = h d z + h d w) (d : ℚ) :
    DistribMulAction H₀ (t.grade v d) where
  smul h z := h.val d z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero h := (AddMonoidHom.mk' (h.val d) (hadd h.val h.property d)).map_zero
  smul_add h := hadd h.val h.property d

/-- The residual group given by a finite group of additive permutations of
the common grades, transported to the universe of the residue field. -/
def ofPerm (H₀ : Subgroup ((d : ℚ) → Equiv.Perm (t.grade v d))) [Finite H₀]
    (hadd : ∀ h ∈ H₀, ∀ (d : ℚ) (z w : t.grade v d), h d (z + w) = h d z + h d w) :
    Residual t v :=
  haveI : Small.{r} H₀ := Countable.toSmall H₀
  { H := Shrink.{r} H₀
    finite := Finite.of_equiv _ (equivShrink H₀)
    action := fun d => letI := permAction H₀ hadd d
      DistribMulAction.compHom (t.grade v d) Shrink.mulEquiv.toMonoidHom }

end Residual

namespace Chart.Coordinates

variable {C : Chart R P} (f : C.Coordinates) {v : ToralPoint D ℚ} {t : Transport R k}
  (hr : ∀ d, (f.leading v d).range = t.grade v d)

/-- The induced permutations of the common grades, with values in a group
equal to their image. -/
def toPerm (H₀ : Subgroup ((d : ℚ) → Equiv.Perm (t.grade v d)))
    (heq : (f.gradePerm hr).range = H₀) : C.fixer v →* H₀ :=
  (f.gradePerm hr).codRestrict H₀ fun g => by rw [← heq]; exact ⟨g, rfl⟩

/-- The reduction of a full fixer onto a finite group of permutations of the
common grades equal to the image of that fixer. -/
def reductionOfRange (H₀ : Subgroup ((d : ℚ) → Equiv.Perm (t.grade v d))) [Finite H₀]
    (hadd : ∀ h ∈ H₀, ∀ (d : ℚ) (z w : t.grade v d), h d (z + w) = h d z + h d w)
    (heq : (f.gradePerm hr).range = H₀)
    (hk : IsOpen {g : rationalPoints C.G | C.Fixes v g ∧ ∀ (d : ℚ) (X Y : f.lattice v d),
      Y.val = g • X.val → f.leading v d Y = f.leading v d X}) :
    f.Reduction (Residual.ofPerm H₀ hadd) :=
  haveI : Small.{r} H₀ := Countable.toSmall H₀
  { red := Shrink.mulEquiv.symm.toMonoidHom.comp (f.toPerm hr H₀ heq)
    onto := by
      intro s
      obtain ⟨g, hg⟩ : (Shrink.mulEquiv s).val ∈ (f.gradePerm hr).range := by
        rw [heq]; exact (Shrink.mulEquiv s).property
      refine ⟨g, ?_⟩
      apply Shrink.mulEquiv.injective
      change Shrink.mulEquiv (Shrink.mulEquiv.symm _) = _
      rw [MulEquiv.apply_symm_apply]
      exact Subtype.ext hg
    kerOpen := by
      have e : ∀ g : C.fixer v, Shrink.mulEquiv.symm.toMonoidHom.comp (f.toPerm hr H₀ heq) g = 1 ↔
          f.gradePerm hr g = 1 := by
        intro g
        change Shrink.mulEquiv.symm _ = 1 ↔ _
        rw [MulEquiv.map_eq_one_iff, Subtype.ext_iff]
        rfl
      have hset : ((Shrink.mulEquiv.symm.toMonoidHom.comp (f.toPerm hr H₀ heq)).ker.map
            (C.fixer v).subtype : Set (rationalPoints C.G)) =
          ((f.gradePerm hr).ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) := by
        ext g
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, MonoidHom.mem_ker.mpr ((e x).mp (MonoidHom.mem_ker.mp hx)), rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, MonoidHom.mem_ker.mpr ((e x).mpr (MonoidHom.mem_ker.mp hx)), rfl⟩
      rw [hset, f.gradePerm_ker_eq hr]
      exact hk
    equivariant := by
      intro d g X Y hY hX hY'
      have hXY : Y = f.latticeAct g d X := Subtype.ext hY
      change (⟨f.leading v d Y, hY'⟩ : t.grade v d) =
        (Shrink.mulEquiv (Shrink.mulEquiv.symm (f.toPerm hr H₀ heq g))).val d
          ⟨f.leading v d X, hX⟩
      rw [MulEquiv.apply_symm_apply]
      change _ = f.gradePerm hr g d (f.reduce v d t (hr d).le X)
      rw [f.gradePerm_reduce hr g X, ← hXY]
      rfl }

end Chart.Coordinates

/-- On one chart, the elements of the full fixer acting trivially on the
leading terms of all coordinate lattices form an open set of rational
points. -/
def KernelOpenStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∀ f : C.Coordinates, IsOpen {g : rationalPoints C.G | C.Fixes v g ∧
      ∀ (d : ℚ) (X Y : f.lattice v d), Y.val = g • X.val → f.leading v d Y = f.leading v d X}

/-- Every element of the first full fixer is matched by an element of the
second full fixer with the same effect on common leading terms. -/
def CommonImageStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    ∀ (f : C.Coordinates) (b : E.Coordinates) (g : rationalPoints C.G), C.Fixes v g →
      ∃ h : rationalPoints E.G, E.Fixes v h ∧
        ∀ (d : ℚ) (X X' : f.lattice v d) (Y Y' : b.lattice v d), X'.val = g • X.val →
          Y'.val = h • Y.val → f.leading v d X = b.leading v d Y →
          f.leading v d X' = b.leading v d Y'

/-- Elements of two full fixers with the same effect on common leading terms
induce the same permutations of the common grades. -/
theorem gradePerm_eq_of_leading {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
    {Q : TameGrading B'} {C : Chart R P} {E : Chart R Q} {t : Transport R k}
    {v : ToralPoint D ℚ} (f : C.Coordinates) (b : E.Coordinates)
    (hf : ∀ d, (f.leading v d).range = t.grade v d) (hb : ∀ d, (b.leading v d).range = t.grade v d)
    (g : C.fixer v) (h : E.fixer v)
    (hc : ∀ (d : ℚ) (X X' : f.lattice v d) (Y Y' : b.lattice v d), X'.val = g.val • X.val →
      Y'.val = h.val • Y.val → f.leading v d X = b.leading v d Y →
      f.leading v d X' = b.leading v d Y') :
    f.gradePerm hf g = b.gradePerm hb h := by
  funext d
  apply Equiv.ext
  intro z
  obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hf d) z
  obtain ⟨Y, hY⟩ := b.reduce_surjective v d t (hb d) (f.reduce v d t (hf d).le X)
  rw [f.gradePerm_reduce hf g X, ← hY, b.gradePerm_reduce hb h Y]
  exact Subtype.ext (hc d X _ Y _ rfl rfl (congrArg Subtype.val hY.symm))

/-- The common residual reductions follow from the descent range, the
compactness of one full fixer, the openness of the kernels on the common
grades and the common image of the two full fixers. -/
theorem commonReduction_of_pieces (hF : FixedGradeStatement.{i,x,y,r,u})
    (hF' : FixedGradeStatement.{i,x,y,r,u'}) (hL : LiftGradeStatement.{i,x,y,r,u})
    (hL' : LiftGradeStatement.{i,x,y,r,u'}) (hT : FixerTopologyStatement.{i,x,y,r,u})
    (hK : KernelOpenStatement.{i,x,y,r,u}) (hK' : KernelOpenStatement.{i,x,y,r,u'})
    (hI : CommonImageStatement.{i,x,y,r,u,u'}) (hI' : CommonImageStatement.{i,x,y,r,u',u}) :
    CommonReductionStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hn hC hE htC htE hv f b
  have rf : ∀ d, (f.leading v d).range = t.grade v d :=
    fun d => le_antisymm (hF htC f v d hv) (hL htC f v d hv)
  have rb : ∀ d, (b.leading v d).range = t.grade v d :=
    fun d => le_antisymm (hF' htE b v d hv) (hL' htE b v d hv)
  have kC := hK hp hn hC htC hv f
  have kE := hK' hp hn hE htE hv b
  have heq : (f.gradePerm rf).range = (b.gradePerm rb).range := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨h, hh, hc⟩ := hI hp hn hC hE htC htE hv f b g.val ((C.mem_fixer v g.val).mp g.property)
      exact ⟨⟨h, (E.mem_fixer v h).mpr hh⟩,
        (gradePerm_eq_of_leading f b rf rb g ⟨h, (E.mem_fixer v h).mpr hh⟩ hc).symm⟩
    · rintro _ ⟨h, rfl⟩
      obtain ⟨g, hg, hc⟩ := hI' hp hn hE hC htE htC hv b f h.val ((E.mem_fixer v h.val).mp h.property)
      exact ⟨⟨g, (C.mem_fixer v g).mpr hg⟩,
        (gradePerm_eq_of_leading b f rb rf h ⟨g, (C.mem_fixer v g).mpr hg⟩ hc).symm⟩
  have := f.finite_gradePerm_range rf (hT hp hn hC htC hv).2 kC
  have hadd : ∀ h ∈ (f.gradePerm rf).range, ∀ (d : ℚ) (z w : t.grade v d),
      h d (z + w) = h d z + h d w := by
    rintro _ ⟨g, rfl⟩ d z w
    exact f.gradePerm_add rf g d z w
  exact ⟨Residual.ofPerm _ hadd, ⟨f.reductionOfRange rf _ hadd rfl kC⟩,
    ⟨b.reductionOfRange rb _ hadd heq.symm kE⟩⟩

end Langlands.Endoscopy.Weighted.Facet
