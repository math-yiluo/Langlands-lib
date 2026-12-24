import Langlands.Endoscopy.CoTempered.ComponentRepeatedCell
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof

/-! # Realization of a reference piece by an induced support grade -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric Saturation
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g i r u v

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι) (s : Finset ι) (Y : Rep.{r} ℂ (C.P s))

local notation "π" => Rep.ρ (coinvariants C s Y)

/-- The induced module is admissible and admits the prescribed operator on
values. The value condition is tested before taking coinvariants. -/
def Realized (B : Module.End ℂ Y) : Prop :=
  IsAdmissible (smoothInduced (C.P s) π) ∧
    ∃ T : Module.End ℂ (SmoothFunctions (C.P s) π), ∀ f x, ∃ y : Y,
      eval (C.P s) π f (C.action.θ.symm x) = quotient C s Y y ∧
      eval (C.P s) π (T f) x = quotient C s Y (B y)

private theorem realized_of_equiv (B : Module.End ℂ Y) (X : Rep.{v} ℂ H)
    (adm : IsAdmissible X.ρ) (A : Module.End ℂ X)
    (q : X.ρ.Equiv (smoothInduced (C.P s) π))
    (hq : ∀ f x, ∃ y : Y,
      eval (C.P s) π (q f) (C.action.θ.symm x) = quotient C s Y y ∧
      eval (C.P s) π (q (A f)) x = quotient C s Y (B y)) : Realized C s Y B := by
  refine ⟨isAdmissible_of_equiv q adm,
    q.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ q.symm.toLinearEquiv.toLinearMap, fun f x => ?_⟩
  have h := hq (q.symm f) x
  rw [Representation.Equiv.apply_symm_apply] at h
  exact h

section Grades

private theorem grade_adm {X : Rep.{v} ℂ H} {n : ℕ} (z : ObjectRepFiltration X n)
    (adm : IsAdmissible X.ρ) (j : Fin n) : IsAdmissible (z.gradedRepresentation j).ρ := by
  let i : (z.subrepresentation j.succ).toRepresentation.IntertwiningMap X.ρ :=
    { toLinearMap := (z.subrepresentation j.succ).toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  exact Unramified.SphericalExistence.isAdmissible_of_surjective
    (compactOpenCofinal_of_nonarchimedean H) (z.gradedProjection j).hom
    (z.gradedProjection_surjective j) (isAdmissible_of_injective i Subtype.val_injective adm)

private theorem induced_grade [T2Space H] (P : Subgroup H) {X : Rep.{v} ℂ P}
    {n : ℕ} (z : ObjectRepFiltration X n) (j : Fin n)
    (adm : IsAdmissible (smoothInduced P X.ρ)) (hc : IsClosed (P : Set H)) (hx : IsSmooth X.ρ)
    (T : Module.End ℂ (SmoothFunctions P X.ρ)) (B : Module.End ℂ X)
    (hB : ∀ i x, x ∈ z.subrepresentation i → B x ∈ z.subrepresentation i)
    (θ : H → H) (hT : ∀ f x, eval P X.ρ (T f) x = B (eval P X.ρ f (θ x))) :
    ∃ (Z : Rep.{max g v} ℂ H) (_ : IsAdmissible Z.ρ) (A : Module.End ℂ Z)
      (e : Z.ρ.Equiv (smoothInduced P (z.gradedRepresentation j).ρ)),
        ∀ f x, eval P _ (e (A f)) x = z.gradedEndomorphism B hB j (eval P _ (e f) (θ x)) := by
  let F := InducedGrades.filtration P z
  let hc' := compactOpenCofinal_of_nonarchimedean H
  exact ⟨_, grade_adm F adm j, F.gradedEndomorphism T (InducedGrades.preserves P z T B hB θ hT) j,
    InducedGrades.equiv P z hc' hc hx j, InducedGrades.equiv_action P z T B hB θ hT hc' hc hx j⟩

variable [T2Space H] (A : Langlands.SmoothRep.{0,g,max g v} ℂ G) {n : ℕ}
    (t : ObjectRepFiltration (source C A s) n) (j : Fin n)
    (hs : s.map C.action.a.toEmbedding = s)
    (ht : ∀ j x, x ∈ t.subrepresentation j → A.representation D.ε x ∈ t.subrepresentation j)
    (hc : IsClosed (C.P s : Set H)) (hU : IsLimitOfCompactSubgroups (C.U s))

local notation "z" => filtration C A s t
local notation "P" => C.P s
local notation "a₀" => Langlands.SmoothRep.restrictSubgroup H A
local notation "T₀" => termTransport C.dec C.closed C.action a₀ a₀ (A.representation D.ε) (C.component A) hs
local notation "hT" => termTransport_eval C.dec C.closed C.action a₀ a₀ (A.representation D.ε) (C.component A) hs
local notation "B₀" => op C A s hs
local notation "h₀" => preserves C A s t hs ht

include hs hU in
omit [T2Space H] in
private theorem realized_of_induced (X : Rep.{u} ℂ H) (adm : IsAdmissible X.ρ)
    (T : Module.End ℂ X) (e : X.ρ.Equiv (smoothInduced P ((z).gradedRepresentation j).ρ))
    (he : ∀ f x, eval P _ (e (T f)) x = (z).gradedEndomorphism B₀ h₀ j
      (eval P _ (e f) (C.action.θ.symm x)))
    (p : (t.subrepresentation j.succ).toRepresentation.IntertwiningMap Y.ρ)
    (hp : Function.Surjective p)
    (hk : ∀ f : t.subrepresentation j.succ, p f = 0 ↔ f.val ∈ t.subrepresentation j.castSucc)
    (B : Module.End ℂ Y)
    (hB : ∀ f, B (p f) = p (t.stepEndomorphism (A.representation D.ε) ht j.succ f)) :
    Realized C s Y B := by
  let b := compareGrade C A s t j hU Y p hp hk
  refine realized_of_equiv C s Y B X adm T (e.trans (smoothInducedEquiv P b)) ?_
  intro f x
  obtain ⟨v, hv⟩ := gradeClass_surjective C A s t j (eval P _ (e f) (C.action.θ.symm x))
  refine ⟨p v, ?_, ?_⟩
  · change eval P _ (smoothInducedEquiv P b (e f)) _ = _
    rw [smoothInducedEquiv_eval, ← hv]
    exact compareGrade_class C A s t j hU Y p hp hk v
  · change eval P _ (smoothInducedEquiv P b (e (T f))) _ = _
    rw [smoothInducedEquiv_eval, he, ← hv, hB]
    exact compareGrade_action C A s t j hU Y p hp hk hs ht v

include hs hc hU in
/-- The operator on the original term descends to the induced support
model, which is admissible as a subquotient of that term. -/
theorem realized_of_grade (adm : IsAdmissible (smoothInduced P (coeff C A s).ρ))
    (p : (t.subrepresentation j.succ).toRepresentation.IntertwiningMap Y.ρ)
    (hp : Function.Surjective p)
    (hk : ∀ f : t.subrepresentation j.succ, p f = 0 ↔ f.val ∈ t.subrepresentation j.castSucc)
    (B : Module.End ℂ Y)
    (hB : ∀ f, B (p f) = p (t.stepEndomorphism (A.representation D.ε) ht j.succ f)) :
    Realized C s Y B := by
  obtain ⟨X, ha, T, e, he⟩ := induced_grade P z j adm hc (coeff_smooth C A s) T₀ B₀ h₀
    C.action.θ.symm hT
  exact realized_of_induced C s Y A t j hs ht hU X ha T e he p hp hk B hB
end Grades

section Direct
variable {J : Subgroup (C.M s)} [CompactSpace (LeftQuotient J)]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ξ : Representation ℂ J V)
    (E : Representation.Equiv ((Y.ρ.toCoinvariants (C.dec s).projection.ker).comp
      (Subgroup.inclusion (C.dec s).levi_le)) (compactInduced J ξ))
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ J)
    (hc : Continuous (C.dec s).projection)

include hc in
/-- Evaluation at one on the compact comparison supplies a direct
presentation of the induced grade, including its component operator. -/
theorem exists_presented (B : Module.End ℂ Y) (T : Module.End ℂ V)
    (hE : ∀ y : Y, eval J ξ (E (Representation.Coinvariants.mk _ (B y))).val 1 =
      T (eval J ξ (E (Representation.Coinvariants.mk _ y)).val 1))
    (h : Realized C s Y B) :
    ∃ F : Piece.{g,max g r} H, Presented D R
      (ξ.comp (splitStagesProjection hR (C.dec s).projection hJ)) T F := by
  obtain ⟨adm, A, hA⟩ := h
  let d := direct C s Y ξ E hR hJ hc
  refine ⟨⟨Rep.of (smoothInduced (C.P s) π), adm, A⟩, d.symm, ?_⟩
  intro f x
  have hh : D.conjugation x = C.action.θ.symm x := by
    apply C.action.θ.injective
    rw [C.action.θ.apply_symm_apply, C.conj, D.conjugation_conjugation]
  obtain ⟨y, hy, hb⟩ := hA (d.symm f) x
  have h₀ := direct_eval C s Y ξ E hR hJ hc (d.symm f) _ y hy
  change eval R _ (d (d.symm f)) _ = _ at h₀
  rw [Representation.Equiv.apply_symm_apply] at h₀
  rw [hh]
  exact (direct_eval C s Y ξ E hR hJ hc _ x (B y) hb).trans
    ((hE y).trans (congrArg T h₀.symm))
end Direct

namespace StableCell
variable {C s} [T2Space H] {Q R : Subgroup H} {w : H}
    (c : StableCell C s Q w)
    (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (B : Module.End ℂ σ.obj)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (c.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)

local notation "O" => Rep.of (compactInduced c.diagram.H (c.restricted σ))

private theorem presented_of_realized
    [CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) w))]
    (hU : IsLimitOfCompactSubgroups (C.U s))
    (T : Module.End ℂ (O)) (hT : ∀ (k : O) (b : C.P s),
      eval _ _ (T k).val b = B (σ.obj.ρ c.y (eval _ _ k.val (c.onP b))))
    (h : Realized C s (O) T) :
    ∃ F : Piece.{g,max g r} H, Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F := by
  have eqJ : c.diagram.J = orbitStabilizer Q (C.M s) w := Subgroup.ext c.mem_J
  let : CompactSpace (LeftQuotient c.diagram.J) := by rw [eqJ]; infer_instance
  refine (c.comparison σ B hB hU).elim fun E hE => ?_
  exact exists_presented C s (O) (c.coefficient σ) E hR
    (fun x => (hJ x).trans (c.mem_J _).symm) c.hc T (c.operator σ B hB)
    (fun k => hE k (T k) (hT k)) h

variable [CompactSpace (LeftQuotient Q)] [SigmaCompactSpace H]
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ G)
    (q : (Langlands.SmoothRep.restrictSubgroup H A).representation.Equiv (smoothInduced Q σ.obj.ρ))
    (hq : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))
    {n : ℕ} (d : OrderedDoubleCosets Q (C.P s) n) (j : Fin n)
    (a : StableCell C s Q (d.representative j))
    (ha : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (a.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    (hm : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈
      orbitStabilizer Q (C.M s) (d.representative j))

include hq in
/-- Existence of a piece for one reference occurrence of the cell. -/
theorem reference [CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) (d.representative j)))]
    (hj : IsFixed d C.action.θ j) (hU : IsLimitOfCompactSubgroups (C.U s))
    (adm : IsAdmissible (smoothInduced (C.P s) (coeff C A s).ρ)) :
    ∃ F : Piece.{g,max g r} H, Presented D R (a.refined σ hR hm) (a.operator σ B ha) F := by
  have hz : ∀ f x, eval Q σ.obj.ρ (q f) (C.action.θ x) = 0 →
      eval Q σ.obj.ρ (q (A.representation D.ε f)) x = 0 := by
    intro f x h
    rw [hq, h, map_zero]
  let T := orbitOperator C A s a.hs σ q hz a.hQ d j hj a.hcQ a.hcP
  refine a.presented_of_realized σ B ha hR hm hU T ?_ ?_
  · intro k b
    have hy : C.action.θ ((d.representative j)⁻¹) =
        a.y.val * ((d.representative j)⁻¹ * (1 : C.P s).val) := by
      simpa only [Subgroup.coe_one, mul_one] using a.hy
    have h := orbitOperator_eval C A s a.hs σ q hz a.hQ d j hj a.hcQ a.hcP B hq a.y 1 hy k b
    rw [one_mul] at h
    exact h
  · exact realized_of_grade C s (orbitRep C s σ d j) A (orderedFlag C A s a.hs q a.hQ d) j
      a.hs (preserves_ordered C A s a.hs q hz a.hQ d) a.hcP hU adm
      (restrict C A s a.hs σ q a.hQ d j hj a.hcQ a.hcP)
      (restrict_surjective C A s a.hs σ q a.hQ d j hj a.hcQ a.hcP)
      (restrict_kernel C A s a.hs σ q a.hQ d j hj a.hcQ a.hcP) T
      (orbitOperator_restrict C A s a.hs σ q hz a.hQ d j hj a.hcQ a.hcP)
end StableCell

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
