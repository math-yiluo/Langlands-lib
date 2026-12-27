import Langlands.Endoscopy.SimultaneousTransfer.TransitionInvariants
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Weyl equivariance of transfer on a Levi matching -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}

namespace SourceLevi
variable (L : SourceLevi X M) (n : L.rationalNormalizer)

omit [CharZero F] in
theorem normalizerIso_point (x : rationalPoints M.G) :
    (L.normalizerIso n).map ((L.normalizerChart n).point x) = x := by
  apply L.L.j_injective
  rw [L.normalizerIso_conj, Normalizer.twisted, ← TwistedSpace.conj_mul, mul_inv_cancel,
    TwistedSpace.conj_one]

omit [CharZero F] in
/-- Transport two rational transversals by the inverse normalizer map,
retaining the rational conjugators for the change of representatives. -/
theorem normalizerEquiv {s t : Set (rationalPoints M.G)} {I J : Type u}
    {a : I → rationalPoints M.G} {b : J → rationalPoints M.G}
    (P : Weighted.MatchingRepresentatives (rationalTwist M.α) ⊤ s a)
    (Q : Weighted.MatchingRepresentatives (rationalTwist M.α) ⊤ t b)
    (ht : ∀ x, x ∈ s ↔ (L.normalizerIso n).map x ∈ t) :
    ∃ e : J ≃ I, ∃ z : J → rationalPoints M.G, ∀ j,
      (rationalTwist M.α).conj (z j) (a (e j)) = (L.normalizerChart n).point (b j) := by
  let B := L.normalizerChart n
  have mem (x) : B.point x ∈ s ↔ x ∈ t := by rw [ht, L.normalizerIso_point]
  choose f hf using fun j => P.covers _ ((mem _).mpr (Q.mem j))
  have wit (j : J) : ∃ z, (rationalTwist M.α).conj z (a (f j)) = B.point (b j) := by
    obtain ⟨z, _, hz⟩ := hf j
    exact ⟨z, hz⟩
  choose z hz using wit
  have inj : Function.Injective f := by
    intro i j hij
    apply Q.separates
    refine ⟨B.group.symm ((z i)⁻¹ * z j), Subgroup.mem_top _, ?_⟩
    apply B.point.injective
    rw [B.orbit, B.group.apply_symm_apply, ← hz i, ← TwistedSpace.conj_mul,
      mul_inv_cancel_left, hij, hz]
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨x, hx⟩ := B.point.surjective (a i)
    obtain ⟨j, u, _, hu⟩ := Q.covers x ((mem x).mp (hx.symm ▸ P.mem i))
    refine ⟨j, P.separates _ _ ⟨z j * B.group u, Subgroup.mem_top _, ?_⟩⟩
    rw [TwistedSpace.conj_mul, hz, ← B.orbit, hu, hx]
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, z, hz⟩

end SourceLevi

namespace LocalMatching.Automorphisms
variable {A : LocalMatching M V} (D : A.Automorphisms.{u,v}) (L : SourceLevi X M)
  (laws : RowLaws.{u}) (coh : X.D.Coherent)

local notation "tw" => rationalTwist M.α
local notation "coef" p:max x:max => A.N.twistRoot * A.N.extend V.E A.A.Δ p (Subtype.val x) *
  (M.D.index x : ℂ)⁻¹

private theorem unit_cancel (b c : ℂˣ) (t : ℂ) :
    (b : ℂ) * ((c⁻¹ : ℂˣ) : ℂ) * ((c : ℂ) * (((b⁻¹ : ℂˣ) : ℂ) * t)) = t := by
  rw [mul_assoc, ← mul_assoc ((c⁻¹ : ℂˣ) : ℂ), Units.inv_mul, one_mul,
    ← mul_assoc, Units.mul_inv, one_mul]

include laws in
/-- The row permutation transports the orbital form and its whole coefficient,
including the full centralizer index and the source character. -/
private theorem term {g : D.R} {n : L.rationalNormalizer}
    (hs : D.action.source g = L.normalizerIso n) (ht : D.action.scalar g = (X.D.ω n.val)⁻¹)
    {p q : Regular V.φ} (pq : (D.action.chart g).paired V.E V.E p q)
    (y : L.L.regular) (x : Regular M.α) (z : rationalPoints M.G)
    (hy : y.val.val ∈ A.N.locus V.E q)
    (hz : (tw).conj z x.val = (L.normalizerChart n).point y.val.val) :
    let d := (M.D.ω z : ℂ) * (((X.D.ω n.val)⁻¹ : ℂˣ) : ℂ)
    (∀ a, M.tests.eval x a = d * M.tests.eval y.val ((L.normalizerChart n).act coh a)) ∧
    coef q y.val = ((D.action.symmetry g).C.weight p.val q.val : ℂ) * (coef p x) * d := by
  let B := L.normalizerChart n
  let r := B.row y
  have hr : (tw).conj z x.val = r.val.val := hz.trans (B.same y).symm
  have moved : (D.action.source g).map r.val.val = y.val.val := by
    rw [hs, B.same, L.normalizerIso_point]
  have hm : r.val.val ∈ A.N.locus V.E p :=
    ((D.action.align g).locus pq _).mpr (moved.symm ▸ hy)
  have move : D.action.Moves g ⟨(p, r.val.val), hm⟩ ⟨(q, y.val.val), hy⟩ := ⟨pq, moved⟩
  have hΔ : A.N.extend V.E A.A.Δ q y.val.val =
      ((D.action.symmetry g).C.weight p.val q.val : ℂ) *
        (((X.D.ω n.val)⁻¹ : ℂˣ) : ℂ) * A.N.extend V.E A.A.Δ p r.val.val := by
    rw [NormData.extend, dite_eq_left hy, NormData.extend, dite_eq_left hm, ← ht]
    exact congrArg Units.val (D.action.factor move)
  have hconj := A.A.law p p 1 (by rw [map_one, one_mul]; exact ⟨1, TwistedSpace.conj_one _ _⟩) z x.val
  rw [hr, map_one, inv_one, Units.val_one, one_mul] at hconj
  have idx : M.D.index y.val = M.D.index x := by
    rw [← Source.index_conj A.measures.source x r.val z hr, ← L.measures.index laws.full y,
      ← L.measures.index laws.full r]
    exact (Source.index_conj coh _ _ n.val (B.ambient y)).symm
  constructor
  · intro a
    have e : M.tests.eval r.val a = ((M.D.ω z)⁻¹ : ℂˣ).val * M.tests.eval x a :=
      Source.eval_conj A.measures.source M.d laws.conjugacy orbitalCharacter x r.val z hr a
    rw [B.eval, e]
    exact (unit_cancel _ _ _).symm
  · rw [idx, hΔ, hconj]
    ring

variable (B : LocalMatching X Y) (W : TargetLevi Y V)
  (compatible : LeviMatching.Compatible L.L W.W B.A A.A) (lifts : D.Lifts L)

include compatible in
/-- A compatible occurrence supplies the ambient regular points needed to
compare the Levi coefficient vectors. No transfer map is needed here. -/
theorem restricts (g : D.R) :
    A.rows.Restricts A.rows (L.weylAction B.measures.source (D.weyl L lifts g)).toLinearMap
      ((D.action.symmetry g).action laws.toDescentLaws).toLinearMap := by
  obtain ⟨n, hs, ht⟩ := lifts g
  rw [D.weyl_of_source L lifts hs]
  let I := D.action.chart g
  let U := interior {q | ∃ p, I.paired V.E V.E p q}
  have du : Dense U := (laws.paired V.H V.J V.H V.J V.θ V.φ V.θ V.φ V.E V.E I).2
  let Z := W.W.commonRows B.N A.N ∩ U
  refine ⟨{q | q.val ∈ Z}, ?_, ?_⟩
  · intro x y he
    have hd := laws.common X.G M.G Y.H V.H Y.J V.J X.α M.α Y.θ Y.φ V.θ V.φ
      Y.E V.E W.W B.N A.N X.D.reductive M.D.reductive X.D.finiteOrder M.D.finiteOrder
    exact Stable.eq_of_dense V.s laws.locallyConstant V.coherent V.tori
      (hd.inter_of_isOpen_right du isOpen_interior) fun q hq => he ⟨q, hq.1.1⟩ hq
  · intro ε hε
    change ε.val ∈ Z at hε
    have sub : U ⊆ {q | ∃ p, I.paired V.E V.E p q} := interior_subset
    obtain ⟨p, pq⟩ := sub hε.2
    obtain ⟨hq, rq, hq'⟩ := hε.1
    let δ : A.N.rows V.E := ⟨p, ((D.action.align g).rows pq).mpr hq⟩
    let P := NormData.consistent (A.reps δ)
    let Q := NormData.consistent (A.reps ε)
    have corr := compatible.classes laws.norm laws.rational ⟨ε.val, rq⟩ hq hq'
    have lift (j : ↥Q.reps) : j.val ∈ L.L.regular := (corr.image _ (Q.classes.mem j)).2.1
    have hl := (D.action.align g).locus pq
    rw [hs] at hl
    obtain ⟨e, z, hz⟩ := L.normalizerEquiv n P.classes Q.classes hl
    have terms (j : ↥Q.reps) := D.term L laws B.measures.source hs ht pq ⟨j.val, lift j⟩
      (e j).val (z j) (Q.classes.mem j) (hz j)
    let wt := (D.action.symmetry g).C.weight p.val ε.val.val
    obtain ⟨w, hw, eq⟩ := LeviMatching.reindex (I := Regular M.α) (J := Regular M.α)
      M.tests.eval M.tests.eval ((L.normalizerChart n).act B.measures.source).toLinearMap
      P.reps Q.reps (fun x => (wt : ℂ) * (coef p x)) (fun y => coef ε.val y)
      e (fun j => (M.D.ω (z j) : ℂ) * (((X.D.ω n.val)⁻¹ : ℂˣ) : ℂ))
      (fun j => (terms j).1) (fun j => (terms j).2)
    have sc : (∑ x ∈ P.reps, Finsupp.single x ((wt : ℂ) * (coef p x))) =
        (wt : ℂ) • A.A.coeff p P := by
      simp only [Factors.coeff, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    rw [sc, Finsupp.support_smul_eq (Units.ne_zero wt)] at hw
    rw [sc, map_smul] at eq
    exact ⟨δ, wt, w, (D.action.symmetry g).eval laws.toDescentLaws p ε.val pq, hw, eq⟩

variable (tests : A.rows.ExistsMatches)

include compatible in
theorem equivariant (g : D.R) (x : M.tests.Q) :
    D.action.stableAction D.matched laws.toDescentLaws g (A.transfer laws.toDescentLaws tests x) =
      A.transfer laws.toDescentLaws tests (L.weylAction B.measures.source (D.weyl L lifts g) x) := by
  have h := A.isTransfer laws.toDescentLaws tests
  exact LinearMap.congr_fun (rowRestriction.1 _ _ _ _ _ _ _ _
    (D.restricts L laws B W compatible lifts g) _ _ h h) x

end LocalMatching.Automorphisms

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F}

omit [CharZero F] in
theorem occurs_of_label {p : Z.Proper} {i : Z.Plus} (hi : Z.label i = some p) :
    ∃ e r, Z.pair e r = i := by
  rcases Z.covered i with top | lower
  · exact absurd (((Z.top_iff i).mpr top).symm.trans hi) (by simp)
  · exact lower

omit [CharZero F] in
theorem coherent_of_label {p : Z.Proper} {i : Z.Plus} (hi : Z.label i = some p) :
    Z.X.D.Coherent := by
  obtain ⟨e, _, _⟩ := occurs_of_label hi
  exact (Z.main e).measures.source

namespace Transitions
variable (D : Z.Transitions.{u,v,w}) (laws : RowLaws.{u}) (ok : D.family.Compatible)
  (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
  (tests : (Z.lower p i hi).rows.ExistsMatches)

local notation "d" => laws.toDescentLaws
local notation "A" => (D.lower p i hi)
local notation "L" => (Z.sourceLevi p)
local notation "T" => LocalMatching.transfer d (Z.lower p i hi) tests
local notation "K" => LocalMatching.Automorphisms.kernelFixed A L (D.lifts p i hi) d
local notation "ρ" => LocalMatching.Automorphisms.onKernelFixed A L (D.lifts p i hi) d

include ok in
/-- Equivariance at the shared lower label, independently of the occurrence used. -/
theorem lower_equivariant (g : (A).R) (x : (Z.M p).tests.Q) :
    (A).action.stableAction (A).matched d g (T x) =
      T ((L).weylAction (coherent_of_label hi) (D.lowerWeyl p i hi g) x) := by
  obtain ⟨e, r, rfl⟩ := occurs_of_label hi
  exact (D.lower p _ hi).equivariant _ laws (Z.main e) (Z.targetLevi e r)
    (ok.relevant e r p hi) (D.lifts p _ hi) tests g x

/-- Transfer into invariants under all representatives with trivial Weyl image. -/
def lowerTransfer : (Z.M p).tests.Q →ₗ[ℂ] K := by
  refine (T).codRestrict _ fun x g => ?_
  change (A).action.stableAction (A).matched d g.val (T x) = T x
  rw [D.lower_equivariant laws ok p i hi tests, show D.lowerWeyl p i hi g.val = 1 from
    g.property, map_one]
  rfl

theorem lowerTransfer_apply (x : (Z.M p).tests.Q) :
    (D.lowerTransfer laws ok p i hi tests x).val = T x := rfl

theorem lowerTransfer_weyl (w : (D.lowerWeyl p i hi).range) (x : (Z.M p).tests.Q) :
    ρ w (D.lowerTransfer laws ok p i hi tests x) =
      D.lowerTransfer laws ok p i hi tests ((L).weylAction (coherent_of_label hi) w.val x) := by
  obtain ⟨g, rfl⟩ := (D.lowerWeyl p i hi).rangeRestrict_surjective w
  apply Subtype.ext
  exact ((A).onKernelFixed_apply L (D.lifts p i hi) d g _).trans
    (D.lower_equivariant laws ok p i hi tests g x)

include ok in
theorem transfer_fixed {x : (Z.M p).tests.Q}
    (hx : ∀ w ∈ (D.lowerWeyl p i hi).range, (L).weylAction (coherent_of_label hi) w x = x) :
    T x ∈ (D.family.diagram d).fixed i := by
  refine (D.fixed_lower_iff d p i hi _).mpr ⟨(D.lowerTransfer laws ok p i hi tests x).property, ?_⟩
  intro w
  exact (D.lowerTransfer_weyl laws ok p i hi tests w x).trans
    (congrArg (D.lowerTransfer laws ok p i hi tests) (hx w.val w.property))

include ok in
theorem transfer_constant_fixed (x : Z.X.tests.Q) :
    T ((L).constant d x) ∈ (D.family.diagram d).fixed i :=
  D.transfer_fixed laws ok p i hi tests fun w _ =>
    (L).weylAction_constant (coherent_of_label hi) d w x

end Transitions
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
