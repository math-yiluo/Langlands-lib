import Langlands.Stabilization.Global.HeckeSplit
import Langlands.Analysis.OperatorTraceProof

/-! # The discrete term of a nonsimple linear parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u k v i

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {Z : HeckeStage F} {A : CuspidalData.{v}} {N : ℕ} (P : HeckeParameter Z K A N)

namespace HeckeParameter

/-- Forget the cuspidal labels in the multiset of real twists of the
isobaric expansion. Each occurrence of a block contributes its own string. -/
def isobaricShifts (s : FormalSum A.Class) : Multiset ℚ :=
  s.bind fun a => ↑(exponents a.n)

private theorem exponents_eq (n : ℕ+) :
    exponents n = (List.range n).map (fun j : ℕ => ((n : ℕ) - (1 : ℚ)) / 2 - (j : ℚ)) := by
  rw [exponents, bind_pure_comp]
  change List.map _ (List.map (fun j : ℕ => (j : ℚ)) (List.range n)) = _
  rw [List.map_map]
  rfl

/-- The largest exponent of a single string forces one block to account
for its full length. Positivity then excludes every other block. -/
theorem card_one_of_shifts {s : FormalSum A.Class} {n : ℕ+}
    (h : isobaricShifts s = ↑(exponents n)) : s.card = 1 := by
  have top : ((n : ℕ) - (1 : ℚ)) / 2 ∈ isobaricShifts s := by
    rw [h, Multiset.mem_coe, exponents_eq, List.mem_map]
    exact ⟨0, List.mem_range.mpr n.pos, by simp⟩
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.mp top
  rw [Multiset.mem_coe, exponents_eq, List.mem_map] at hx
  obtain ⟨j, _, hj⟩ := hx
  have hn : (n : ℕ) ≤ (a.n : ℕ) := by
    have le : (n : ℚ) ≤ (a.n : ℚ) := by linarith [show (0 : ℚ) ≤ j by positivity]
    exact_mod_cast le
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have size := congrArg Multiset.card h
  simp only [isobaricShifts, Multiset.cons_bind, Multiset.card_add, Multiset.coe_card,
    exponents_eq, List.length_map, List.length_range] at size
  have ht : t = 0 := by
    by_contra ne
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ne
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
    simp only [Multiset.cons_bind, Multiset.card_add, Multiset.coe_card,
      List.length_map, List.length_range] at size
    have := b.n.pos
    omega
  simp [ht]

/-- A single cuspidal block, without imposing self-duality. -/
def blockPolynomial (w : FinitePlace K) (b : GlobalGL.Block A.Class) : Polynomial ℂ :=
  ((exponents b.n).map fun e =>
    Matrix.charpoly (((Real.rpow (Ideal.absNorm w.asIdeal) (-(e : ℝ)) : ℝ) : ℂ) •
      (lWeil (P.finite w b.m b.label).val frobenius).val)).prod

/-- The part of uniqueness of general linear isobaric support needed for a
comparison against the discrete spectrum. -/
def SeparatesBlocks : Prop :=
  ∀ (ψ : LinearParameters A N) (b : GlobalGL.Block A.Class), b.degree = N →
    (∀ᶠ v : FinitePlace F in cofinite, ∀ w : FinitePlacesAbove K v,
      b.label ∈ P.unramified w.val b.m ∧
      (∀ a ∈ ψ.val.val, a.label ∈ P.unramified w.val a.m) ∧
      P.blockPolynomial w.val b =
        LinearParameters.polynomial (P.finite w.val) (Ideal.absNorm w.val.asIdeal) ψ) →
    isobaricShifts ψ.val.val = ↑(exponents b.n)

/-- Realization of a single block in the standard coordinates at almost
all finite places. -/
def HasBlock {V : Finset (FinitePlace F)} (d : Z.U.CAAt Z.D V)
    (b : GlobalGL.Block A.Class) : Prop :=
  b.degree = N ∧ ∀ᶠ v : FinitePlace F in cofinite, ∀ hv : v ∉ V,
    ∀ w : FinitePlacesAbove K v, b.label ∈ P.unramified w.val b.m ∧
    ∀ x : FrobeniusLift (Z.U.L v).toMatrixLGroup, Quotient.mk _ x = d.val.value v hv →
      let j := P.std.index v (fun h => hv (d.val.good h)) w
      Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
        P.blockPolynomial w.val b

theorem card_one_of_class_eq (hs : P.SeparatesBlocks)
    {V : Finset (FinitePlace F)} {d : Z.U.CAAt Z.D V}
    {b : GlobalGL.Block A.Class} (hb : P.HasBlock d b)
    {ψ : LinearParameters A N} (he : classOf d = P.c ψ) : ψ.val.val.card = 1 := by
  apply card_one_of_shifts (n := b.n)
  apply hs ψ b hb.1
  have hclass : d.val.toClass = (P.family ψ).val.toClass := congrArg Subtype.val he
  have same : ∀ᶠ v in cofinite, ∀ hv : v ∉ V, ∀ hp : v ∉ P.bad ψ,
      d.val.value v hv = (P.family ψ).val.value v hp := Quotient.exact hclass
  have out : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
  have good : ∀ᶠ v in cofinite, v ∉ P.bad ψ := (P.bad ψ).finite_toSet.compl_mem_cofinite
  filter_upwards [same, hb.2, out, good] with v eq h hv hp
  intro w
  obtain ⟨x, hx⟩ := Quotient.exists_rep (d.val.value v hv)
  exact ⟨(h hv w).1, P.good ψ v hp w,
    ((h hv w).2 x hx).symm.trans (P.satake ψ v hp w x (hx.trans (eq hv hp)))⟩

end HeckeParameter

variable [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
  {D : Type u} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] {κ : Type k} (H : HeckeLevi Z D κ)
  {V : Finset (FinitePlace F)} (J : HeckeJoint Z V)

namespace HeckeLevi

/-- Spectral support input from the classification of the general linear
discrete spectrum, only for labels with a selected isotypic part. -/
def DiscreteBlocks : Prop :=
  ∀ a : J.pairs, ((J.label a).parts Z.U.K V H.B.action H.B.norm_action).Nonempty →
    ∃ b, P.HasBlock (J.family a) b

theorem main_zero_of_empty (a : J.pairs)
    (he : (J.label a).parts Z.U.K V H.B.action H.B.norm_action = ∅)
    (f : Z.Level V) : H.main J f a = 0 := by
  have hz : mainSpace (J.label a) Z.U.K V H.B = ⊥ := by
    unfold mainSpace
    rw [he]
    simp only [selectedSpan, iSup_of_empty]
    exact IsClosed.submodule_topologicalClosure_eq (by simp)
  let _ : Subsingleton (mainSpace (J.label a) Z.U.K V H.B) := by
    rw [hz]
    infer_instance
  have op (p : D) : mainOp (J.label a) Z.U.K V H.B (H.test (includeLevel f)) p = 0 :=
    ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  simp only [main, op, operatorTrace_zero, integral_zero]

omit [MeasurableSpace D] [BorelSpace D] in
theorem empty_of_nonsimple (hs : P.SeparatesBlocks) (hd : H.DiscreteBlocks P J)
    (ψ : LinearParameters A N) (hn : ψ.val.val.card ≠ 1)
    (a : J.pairs) (ha : classOf (J.family a) = P.c ψ) :
    (J.label a).parts Z.U.K V H.B.action H.B.norm_action = ∅ := by
  by_contra ne
  obtain ⟨b, hb⟩ := hd a (Set.nonempty_iff_ne_empty.mpr ne)
  exact hn (P.card_one_of_class_eq hs hb ha)

/-- The discrete sum vanishes before introducing any proper Levi terms. -/
theorem main_sum_zero (hs : P.SeparatesBlocks) (hd : H.DiscreteBlocks P J)
    (ψ : LinearParameters A N) (hn : ψ.val.val.card ≠ 1)
    (t : ℝ) (f : Z.Level V) :
    (∑' a : J.fibre (id ∘ classOf) t (P.c ψ), H.main J f a.val) = 0 := by
  trans ∑' _ : J.fibre (id ∘ classOf) t (P.c ψ), (0 : ℂ)
  · exact tsum_congr fun a =>
      H.main_zero_of_empty J a.val (H.empty_of_nonsimple P J hs hd ψ hn _ a.property.2) f
  · exact tsum_zero

/-- For an individual nonzero term, an identification of its class with
a parameter suffices. The single block used in `DiscreteBlocks` need not
itself have been given with any self-duality data. -/
theorem simple_of_main_ne_zero (hs : P.SeparatesBlocks) (hd : H.DiscreteBlocks P J)
    (f : Z.Level V) (a : J.pairs) (hne : H.main J f a ≠ 0)
    {ψ : LinearParameters A N} (ha : P.c ψ = classOf (J.family a)) :
    ψ.val.val.card = 1 ∧ ψ.val.val.Nodup := by
  have hc : ψ.val.val.card = 1 := by
    by_contra hn
    exact hne (H.main_zero_of_empty J a (H.empty_of_nonsimple P J hs hd ψ hn a ha.symm) f)
  obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hc
  exact ⟨hc, by rw [hb]; simp⟩

variable [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]

/-- Both comparisons concern the same test and the same spectral labels. -/
def ProperOnly {E : Type i} (B : HeckeSystem Z E) (C : ℝ → Z.U.ClassParts Z.D)
    (C' : ℝ → B.Classes) (ψ : LinearParameters A N) (f : Z.Level V) : Prop :=
  let T := J.fibre (id ∘ classOf) (P.t ψ) (P.c ψ)
  H.Comparison.{u,k,0,i} J id (P.t ψ) (P.c ψ) (C (P.t ψ))
    (fun g => ∑' j : T, H.main J g j.val) ∧
  (∑' j : T, H.main J f j.val) = 0 ∧
  P.form id C ψ (includeLevel f) = H.remainder J T f ∧
  ∀ g : B.Tests, B.Matching V f g →
    H.remainder J T f = ∑ e ∈ B.active V, B.iota e * B.contribution P id C' ψ e (g e)

theorem properOnly_of_comparison {E : Type i} (B : HeckeSystem Z E)
    (C : ℝ → Z.U.ClassParts Z.D) (C' : ℝ → B.Classes)
    (hC : B.Specializes P id C C') (ψ : LinearParameters A N)
    (hs : P.SeparatesBlocks) (hd : H.DiscreteBlocks P J) (hn : ψ.val.val.card ≠ 1)
    (hc : H.Comparison.{u,k,0,i} J id (P.t ψ) (P.c ψ) (C (P.t ψ))
      (fun g => ∑' j : J.fibre (id ∘ classOf) (P.t ψ) (P.c ψ), H.main J g j.val))
    (f : Z.Level V) : H.ProperOnly P J B C C' ψ f := by
  have hz := H.main_sum_zero P J hs hd ψ hn (P.t ψ) f
  have he := (hc f).2.2.2.2.2.1
  simp only [hz, zero_add] at he
  exact ⟨hc, hz, he, fun g hg => he.symm.trans (hC.level ψ V J.good f g hg)⟩

end HeckeLevi

/-- Put a global test at every sufficiently large level. -/
theorem HeckeStage.eventually_atLevel (Z : HeckeStage F) (h : HeckeLevelsStatement)
    (f : Z.D.space) : ∀ᶠ V : Finset (FinitePlace F) in atTop,
      ∃ fV : Z.Level V, includeLevel fV = f := by
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨V, _, hv⟩ := (h Z.D Z.U.K Z.levels).2.1 b Z.V
  filter_upwards [eventually_ge_atTop V] with W hw
  exact ⟨⟨f.val, (hv W hw).2 _ f.property hb⟩, rfl⟩

/-- Specialization of the twisted comparison to nonsimple parameters.
The auxiliary predicate retains any further restrictions on the choice
of joint data at the cofinal levels. -/
def HeckeParameterSplitStatement : Prop :=
  HeckeCorollaryStatement.{i,v} → HeckeLevelsStatement → HeckeDescentStatement →
  HeckeTermStatement → HeckeSumStatement.{i,0} → HeckeComparisonStatement.{i,0} →
  HeckeSplitStatement.{u,k,0,i} → FixedRadiusStatement.{u,0,k} →
  HeckeJointStatement.{u,0,k,0} → HeckeOrdinaryStatement.{u} → HeckeDiscreteStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{v}} {N : ℕ} {Z : HeckeStage F}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom] (P : HeckeParameter Z K A N)
    {E : Type i} (B : HeckeSystem Z E) (I : ℝ → Z.D.space →ₗ[ℂ] ℂ)
    (R : ℝ → Z.U.LevelParts Z.D) (L : ℝ → B.Forms), B.Stabilizes I R L →
    ∃ C R' C', B.Expansions I R L C R' C' ∧ B.Specializes P id C C' ∧
    ∀ {D : Type u} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
      [MeasurableSpace D] [BorelSpace D] {κ : Type k} (H : HeckeLevi Z D κ)
      [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
      (ψ : LinearParameters A N), P.SeparatesBlocks → ψ.val.val.card ≠ 1 →
    ∀ Q : ∀ V, HeckeJoint Z V → Prop,
      (∃ᶠ V : Finset (FinitePlace F) in atTop, ∃ J : HeckeJoint Z V,
        Q V J ∧ H.AtRadius J (P.t ψ) (I (P.t ψ)) ∧ H.DiscreteBlocks P J) →
      ∀ f : Z.D.space, ∃ᶠ V : Finset (FinitePlace F) in atTop,
        ∃ (fV : Z.Level V) (J : HeckeJoint Z V),
          includeLevel fV = f ∧ Q V J ∧ H.ProperOnly P J B C C' ψ fV

end Langlands.Stabilization.Global
