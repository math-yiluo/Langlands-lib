import Langlands.Stabilization.Elliptic.SL2.StrongIndexConjugation
import Langlands.Stabilization.Elliptic.SL2.StrongIndexNonsplit
import Langlands.Stabilization.Elliptic.SL2.RealizationProof

/-! # Strongly regular elliptic classes of SL₂: the torus models and the trace equivalence -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


variable {F : Type} [Field F] [NumberField F]

/-! ### Torus models -/

section Models

local notation "R" => CommRingCat.of F
local notation "K" => AlgebraicClosure F

variable {d : F} [Fact (¬ IsSquare d)]

omit [NumberField F] in
/-- The section of a torus point has the embedded matrix. -/
theorem rationalCoordinates_point (m : TorusModel d) (z : Torus d) :
    rationalCoordinates (m.point z) = embed d z := by
  rw [rationalCoordinates_apply, m.matrix z F]
  exact Matrix.SpecialLinearGroup.ext _ _ fun i j => rfl

omit [NumberField F] in
/-- A section lies in its own centralizer. -/
theorem self_mem_pointCentralizer (x : SectionPoints F (group F)) :
    x ∈ ((group F).pointCentralizer x).carrier (𝟙_ (Over (Spec R))) := by
  rw [mem_pointCentralizer, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

/-- The torus point of a regular element of the norm-one torus. -/
def TorusModel.torusPoint (m : TorusModel d) (z : RegularPoints d) :
    rationalPoints m.choice.torus.toGrp :=
  ((m.centralizer z.val z.2).pointsEquiv _).symm ⟨m.point z.val, self_mem_pointCentralizer _⟩

omit [NumberField F] in
theorem TorusModel.map_torusPoint (m : TorusModel d) (z : RegularPoints d) :
    rationalPoints.map m.choice.inclusion (m.torusPoint z) = m.point z.val :=
  SubgroupFunctor.IsRepresentedBy.pointsEquiv_symm_comp _ _

/-- The strong representative of a regular element of the norm-one torus. -/
def TorusModel.rep (m : TorusModel d) (z : RegularPoints d) : StrongRepresentative F (group F) where
  a := m.choice
  t := m.torusPoint z
  elliptic := (normOne_kottwitzGroup F d m.choice (Iso.refl _) (choice_parts m.choice).2).1
  centralizer := by
    rw [m.map_torusPoint z]
    exact m.centralizer z.val z.2

theorem TorusModel.rep_element (m : TorusModel d) (z : RegularPoints d) :
    (m.rep z).element = m.point z.val :=
  m.map_torusPoint z

theorem TorusModel.rep_stable (m : TorusModel d) (z : RegularPoints d) :
    (m.rep z).stable = geometric z.val := by
  change ConjClasses.mk (extendSection F (group F) K (m.rep z).element) = _
  rw [extendSection_closure, m.rep_element, rationalCoordinates_point]
  rfl

/-- A strong representative in the geometric class of a regular torus point is
conjugate to the torus section by an invertible rational matrix. -/
theorem TorusModel.exists_conj (m : TorusModel d) (z : RegularPoints d)
    (r : StrongRepresentative F (group F)) (h : r.stable = geometric z.val) :
    ∃ g : GL (Fin 2) F, r.element = m.point z.val ≫ (conjMap R g).hom.hom := by
  have hc : IsConj (Matrix.SpecialLinearGroup.map (algebraMap F K) (embed d z.val))
      (Matrix.SpecialLinearGroup.map (algebraMap F K) (rationalCoordinates r.element)) := by
    have h' : ConjClasses.mk (extendSection F (group F) K r.element) = geometric z.val := h
    rw [extendSection_closure, geometric, ConjClasses.mk_eq_mk_iff_isConj] at h'
    have h'' := ((coordinates F K).toMonoidHom.map_isConj h').symm
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using h''
  obtain ⟨h1, h2, -, -⟩ := conjugacy.{0, 0} F d z.val z.2
  have htr := (h1 K (rationalCoordinates r.element)).mp hc
  obtain ⟨g, hg⟩ := (h2 (rationalCoordinates r.element)).mp htr
  refine ⟨g, rationalCoordinates.injective ?_⟩
  rw [rationalCoordinates_conj, rationalCoordinates_point]
  apply Subtype.ext
  have hv := congrArg Units.val hg
  simp only [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hv
  rw [coe_matrixConj, hv]

/-- The torus of a strong representative in the class of a regular torus point. -/
theorem TorusModel.nonempty_iso (m : TorusModel d) (z : RegularPoints d)
    (r : StrongRepresentative F (group F)) (h : r.stable = geometric z.val) :
    Nonempty (r.a.torus ≅ WeilGm.normOneCommGroupScheme R (Extension d)) := by
  obtain ⟨g, hg⟩ := m.exists_conj z r h
  have hcomap : ((group F).pointCentralizer r.element).comap (conjIso R g).hom =
      (group F).pointCentralizer (m.point z.val) := by
    rw [hg]
    exact pointCentralizer_comap (conjIso R g) (m.point z.val)
  exact ⟨(CommGroupScheme.isoOfGroupIso
    (SubgroupFunctor.IsRepresentedBy.isoOfComap (m.centralizer z.val z.2) r.centralizer
      (conjIso R g) hcomap)).symm⟩

/-- A strong representative in the geometric class of a regular torus point has the
norm-one torus as torus, and its Kottwitz group has two elements. -/
theorem torus_of_stable (z : RegularPoints d) (r : StrongRepresentative F (group F))
    (h : r.stable = geometric z.val) :
    Nonempty (r.a.torus ≅ WeilGm.normOneCommGroupScheme R (Extension d)) ∧
      Nat.card (kottwitzGroup r.a) = 2 := by
  obtain ⟨m⟩ := ((realization F).2.2 d).1
  obtain ⟨e⟩ := m.nonempty_iso z r h
  exact ⟨⟨e⟩, (normOne_kottwitzGroup F d r.a e (choice_parts r.a).2).2.2.2.2.1⟩

end Models

/-! ### The trace equivalence -/

section Traces

variable {p : ∀ E : Quadratics F, Presentation E}

omit [NumberField F] in
/-- A strong representative lies in the class of the trace of its rational matrix. -/
theorem TraceIndex.stable_eq_cl (I : TraceIndex p) (r : StrongRepresentative F (group F))
    (t : EllipticTrace F) (ht : (rationalCoordinates r.element).val.trace = t.val) :
    r.stable = I.cl t := by
  change ConjClasses.mk (extendSection F (group F) (AlgebraicClosure F) r.element) = _
  rw [extendSection_closure]
  exact (I.rational t _).mpr ht

/-- The class of every nonsplit trace is the class of a strong representative. -/
theorem TraceIndex.cl_mem_range (I : TraceIndex p) (t : EllipticTrace F) :
    I.cl t ∈ Set.range (StrongRepresentative.stable (F := F) (G := group F)) := by
  obtain ⟨⟨⟨E, z⟩, hz⟩⟩ : Nonempty {v : TorusPoints p // I.tr v = t} :=
    (Nat.card_pos_iff.mp (by rw [I.card t]; norm_num)).1
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  obtain ⟨m⟩ := ((realization F).2.2 (p E).d).1
  refine ⟨m.rep z, ?_⟩
  rw [m.rep_stable, ← hz, I.cl_spec]

/-- The class of a nonsplit trace as a strong class. -/
def TraceIndex.strongClass (I : TraceIndex p) (t : EllipticTrace F) : StrongClass F (group F) :=
  ⟨I.cl t, I.cl_mem_range t⟩

/-- If every strong representative has a rational matrix of nonsplit trace, then the
trace index is a bijection from nonsplit traces onto strong classes. -/
theorem TraceIndex.bijective_strongClass (I : TraceIndex p)
    (hN : ∀ r : StrongRepresentative F (group F),
      ¬ IsSquare ((rationalCoordinates r.element).val.trace ^ 2 - 4)) :
    Function.Bijective I.strongClass := by
  refine ⟨fun s t h => I.cl.injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨x, r, rfl⟩
  exact ⟨⟨_, hN r⟩, Subtype.ext (I.stable_eq_cl r _ rfl).symm⟩

end Traces

/-- The statement follows from the nonsplit trace of strong representatives. -/
theorem strongIndex_of_nonsplit
    (hN : ∀ (F : Type) [Field F] [NumberField F] (r : StrongRepresentative F (group F)),
      ¬ IsSquare ((rationalCoordinates r.element).val.trace ^ 2 - 4)) :
    StrongIndexStatement := by
  intro F _ _ p I
  refine ⟨⟨Equiv.ofBijective _ (I.bijective_strongClass (hN F)), fun t => rfl⟩,
    choice_parts, fun E z r h => ?_⟩
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  exact torus_of_stable z r h

/-- Every trace index identifies nonsplit traces with the strongly regular elliptic classes
of `SL₂` that have a rational representative. -/
theorem strongIndex : StrongIndexStatement :=
  strongIndex_of_nonsplit fun _ _ _ r => strongRepresentative_nonsplit r

end Langlands.Stabilization.Elliptic.SL2
