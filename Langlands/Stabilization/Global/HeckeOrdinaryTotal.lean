import Langlands.Stabilization.Global.HeckeOrdinarySites
import Langlands.Stabilization.Global.HeckeLinkChange
import Langlands.Stabilization.Global.HeckePrincipal
import Langlands.Stabilization.Global.HeckeAuxiliaryProof
import Langlands.Stabilization.Global.HeckeLevelsProof

/-! # Summing the connected comparison over elliptic classes and radii -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeOrdinaryTotal
open HeckeAuxiliaryRead HeckeDiagram HeckeOrdinarySites

universe r u v w a y
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A} {P : HeckeOrdinarySites.Data.{r,u,v,w} D} (h : P.Hypotheses)
  {N : Diagram.Parameters.{r,u,a} A} {R : N.Radii} (hc : D.Covers.{r,u,a,y} R)
  (i : Idx) (f : (D.X i).D.space)

abbrev Radius := {t : ℝ // 0 ≤ t}

/-- Existence of height coordinates with the two test space compatibilities. -/
def Heights : Prop :=
  ∀ j hq, ∃ H : (D.C j).Height, (h.chartFamily j hq).HeightRead H

/-- The actual stable trace on any compatible lift of the projected component. -/
def StableValue (Q : OrdinaryChart.{r,u,v,w} D i) (z : ℂ) : Prop :=
  letI := Q.finiteType
  (∃ H : (D.C i).Height, Q.HeightRead H) ∧
  ∀ H : (D.C i).Height, Q.HeightRead H → (∃ φ, Q.Lifts H f φ) ∧
    ∀ φ, Q.Lifts H f φ → Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ = z

variable {h} (hh : Heights h)

include hh hc in
theorem stable (hq : Quasi A i) :
    HasSum (fun t : Radius => D.residual i t.val f) (∑' t : Radius, D.residual i t.val f) ∧
    StableValue i f (h.chartFamily i hq) (∑' t : Radius, D.residual i t.val f) := by
  have hv := fun H hr => h.on_lifts i hq hc.inputs H hr f
  obtain ⟨H, hr⟩ := hh i hq
  obtain ⟨φ, hφ⟩ := (hv H hr).1
  refine ⟨((hv H hr).2 φ hφ).1.2.2.2.2.2.summable.hasSum, hh i hq, fun K hk => ?_⟩
  exact ⟨(hv K hk).1, fun ψ hψ => ((hv K hk).2 ψ hψ).1.2.2.2.2.2.tsum_eq.symm⟩

/-- The unweighted elliptic summand on the extension by zero. -/
def value (d : (A.site i).S.Eell) (t : Radius) : ℂ :=
  A.evaluation i t.val ((D.C i).extend f) d

def entry (p : (A.site i).S.Eell × Radius) : ℂ :=
  ((A.site i).S.iota p.1 : ℂ) * value i f p.1 p.2

variable (c : ProperClass (A.site i).S)

theorem proper (t : Radius) : value i f c.val t =
    A.transferred i c t.val ((D.C i).extend f) := by
  simp only [value, Diagram.evaluation, full, dite_eq_left c.property]

theorem self {d : (A.site i).S.Eell} (hd : IsSelf (A.site i).S d) (t : Radius) :
    value i f d t = D.residual i t.val f := by
  rw [value, Diagram.evaluation, full, dite_eq_right (not_not.mpr hd)]
  rfl

include hc hh in
theorem target (g : (D.X (A.next i c)).D.space) (hg : (D.M i c).Matches f g) :
    HasSum (value i f c.val) (∑' t, value i f c.val t) ∧
    StableValue (A.next i c) g (h.chartFamily _ (A.link i c).target_quasi)
      (∑' t, value i f c.val t) := by
  have he : value i f c.val = fun t : Radius => D.residual (A.next i c) t.val g := by
    funext t
    rw [proper i f c t]
    exact (heckeProper D hc.inputs i t.val t.property).transfer c f g hg
  rw [he]
  exact stable hc _ g hh (A.link i c).target_quasi

include hc hh in
theorem by_class (d : (A.site i).S.Eell) : Summable (value i f d) := by
  by_cases hd : IsSelf (A.site i).S d
  · exact (stable hc i f hh hd.1).1.summable.congr fun t => (self i f hd t).symm
  · let e : ProperClass (A.site i).S := ⟨d,hd⟩
    obtain ⟨g,hg⟩ := exists_matches heckeLevels D hc.inputs i e f
    exact (target hc i f hh e g hg).1.summable

include hc hh in
theorem joint : Summable (entry i f) := by
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun p => norm_nonneg (entry i f p))).mpr ⟨?_, ?_⟩
  · intro d
    exact ((by_class hc i f hh d).mul_left ((A.site i).S.iota d : ℂ)).norm
  · obtain ⟨s, hs⟩ := bounded A i ((D.C i).extend f)
    let T : Set (A.site i).S.Eell := {d | IsSelf (A.site i).S d}
    have hT : T.Subsingleton := by
      rintro d ⟨_, h₁, rfl⟩ e ⟨_, h₂, rfl⟩
      rfl
    refine summable_of_hasFiniteSupport
      ((hT.finite.union (s.finite_toSet.image Subtype.val)).subset ?_)
    intro d hd
    by_contra hn
    have hne : ¬ IsSelf (A.site i).S d := fun h => hn (.inl h)
    let e : ProperClass (A.site i).S := ⟨d,hne⟩
    have he : e ∉ s := fun he => hn (.inr ⟨e,he,rfl⟩)
    apply hd
    change (∑' t : Radius, ‖entry i f (e.val,t)‖) = 0
    refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
    intro t
    simp only [entry, proper i f e, outside A i e hs he, mul_zero, norm_zero]

variable (hp : Quasi A i → (A.site i).S.IsRelevant (A.site i).S.principal)

include hc hp in
theorem shell (t : Radius) :
    HasSum (fun d => entry i f (d,t)) ((D.C i).invariant t.val f) := by
  have he : A.endoscopic i t.val = (A.site i).ordinary t.val := by
    by_cases hq : Quasi A i
    · exact A.endoscopic_quasi i hq _
    obtain ⟨W, hw⟩ := hc.comparison i hq _ t.property
    exact (A.endoscopic_eq_iff_above i _ W).mpr hw
  have hs := A.endoscopic_hasSum i
    (fun hq => ⟨hp hq, HeckePrincipal.elliptic (A.site i).S.principal_isPrincipal⟩)
    (fun _ hd => HeckePrincipal.iota hd) t.val ((D.C i).extend f)
  rw [he] at hs
  exact hs

include hc hh in
/-- A change of auxiliary group may be made separately on every shell. -/
theorem refined (B : ∀ _ : Radius, Refinement D i c)
    (hb : ∀ t, (B t).Valid t.val) (g : ∀ t, (B t).Test)
    (hg : ∀ t, (B t).Matches ((D.C i).extend f) (g t)) :
    HasSum (fun t => (B t).eval t.val (g t)) (∑' t, value i f c.val t) := by
  refine (by_class hc i f hh c.val).hasSum.congr_fun fun t => ?_
  exact ((proper i f c t).trans ((B t).term_eq hc.inputs t.property (hb t) (hg t))).symm

def total : ℂ := ∑' t : Radius, (D.C i).invariant t.val f

include hc hh hp in
theorem both :
    HasSum (entry i f) (total i f) ∧
    HasSum (fun t : Radius => (D.C i).invariant t.val f) (total i f) ∧
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * ∑' t, value i f d t) (total i f) := by
  have hs := (joint hc i f hh).hasSum
  have hr : HasSum (fun t : Radius => (D.C i).invariant t.val f) (∑' p, entry i f p) :=
    ((Equiv.prodComm Radius (A.site i).S.Eell).hasSum_iff.mpr hs).prod_fiberwise
      (shell hc i f hp)
  have ht : total i f = ∑' p, entry i f p := hr.tsum_eq
  rw [ht]
  exact ⟨hs, hr, hs.prod_fiberwise fun d =>
    (by_class hc i f hh d).hasSum.mul_left ((A.site i).S.iota d : ℂ)⟩

/-- Comparison on the ordinary lift, including the series over proper
elliptic classes with each entire radius sum taken first. -/
def OnLifts (Q : OrdinaryChart.{r,u,v,w} D i) : Prop :=
  letI := Q.finiteType
  StableValue i f Q (∑' t : Radius, D.residual i t.val f) ∧
  ∀ H : (D.C i).Height, Q.HeightRead H → ∀ φ, Q.Lifts H f φ →
    Q.spectrum.trace Q.d φ = total i f ∧
    HasSum (fun c : ProperClass (A.site i).S =>
      ((A.site i).S.iota c.val : ℂ) * ∑' t, value i f c.val t) (Q.B.distribution φ)

include hc hh in
theorem onLifts (hq : Quasi A i) : OnLifts i f (h.chartFamily i hq) := by
  let Q := h.chartFamily i hq
  let _ := Q.finiteType
  refine ⟨(stable hc i f hh hq).2, ?_⟩
  intro H hr φ hφ
  obtain ⟨hv, hd⟩ := (h.on_lifts i hq hc.inputs H hr f).2 φ hφ
  refine ⟨hv.2.2.2.2.1.tsum_eq.symm, ?_⟩
  let inc : ProperClass (A.site i).S × Radius → (A.site i).S.Eell × Radius :=
    fun p => (p.1.val,p.2)
  have hi : Function.Injective inc := by
    intro p q he
    obtain ⟨he₁, he₂⟩ := Prod.ext_iff.mp he
    exact Prod.ext (Subtype.ext he₁) he₂
  have hs := ((joint hc i f hh).comp_injective hi).hasSum
  have hp' : HasSum (fun t : Radius => A.proper i t.val ((D.C i).extend f))
      (∑' p, entry i f (inc p)) := by
    refine ((Equiv.prodComm Radius (ProperClass (A.site i).S)).hasSum_iff.mpr hs).prod_fiberwise
      fun t => (A.proper_hasSum i t.val ((D.C i).extend f)).congr_fun fun e => ?_
    exact congrArg (((A.site i).S.iota e.val : ℂ) * ·) (proper i f e t)
  rw [← hp'.unique hd]
  exact hs.prod_fiberwise fun e =>
    (by_class hc i f hh e.val).hasSum.mul_left ((A.site i).S.iota e.val : ℂ)

/-- The full comparison on a component, with no choice of transfer in
the definition of a class total. -/
structure Conclusion : Prop where
  component : (D.C i).extend f (D.C i).index = (D.C i).restrict f
  zero : ∀ j, j ≠ (D.C i).index → (D.C i).extend f j = 0
  atRadius : ∀ t : Radius, (D.C i).OnComponent t.val f ∧
    HasSum (fun d => entry i f (d,t)) ((D.C i).invariant t.val f)
  all : HasSum (entry i f) (total i f) ∧
    HasSum (fun t : Radius => (D.C i).invariant t.val f) (total i f) ∧
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * ∑' t, value i f d t) (total i f)
  principal : ∀ d, IsSelf (A.site i).S d →
    (A.site i).S.iota d = 1 ∧ value i f d = fun t => D.residual i t.val f
  quasi : ∀ hq : Quasi A i, OnLifts i f (h.chartFamily i hq)
  properTerms : ∀ e : ProperClass (A.site i).S,
    (∃ g, (D.M i e).Matches f g) ∧
    (∀ g, (D.M i e).Matches f g →
      HasSum (value i f e.val) (∑' t, value i f e.val t) ∧
      StableValue (A.next i e) g (h.chartFamily _ (A.link i e).target_quasi)
        (∑' t, value i f e.val t)) ∧
    ∀ B : ∀ _ : Radius, Refinement D i e,
      (∀ t, (B t).Valid t.val) → ∀ g : ∀ t, (B t).Test,
      (∀ t, (B t).Matches ((D.C i).extend f) (g t)) →
      HasSum (fun t => (B t).eval t.val (g t)) (∑' t, value i f e.val t)

include hc hh hp in
theorem comparison : Conclusion (h := h) i f := by
  obtain ⟨ha, hb, he, _⟩ := heckeComponent (D.C i) f
  exact ⟨ha, hb, fun t => ⟨(he t.val).1, shell hc i f hp t⟩,
    both hc i f hh hp, fun _ hd => ⟨HeckePrincipal.iota hd, funext (self i f hd)⟩,
    onLifts hc i f hh, fun e =>
      ⟨exists_matches heckeLevels D hc.inputs i e f, target hc i f hh e, refined hc i f hh e⟩⟩

end Langlands.Stabilization.Global.HeckeOrdinaryTotal

namespace Langlands.Stabilization.Global
open HeckeOrdinaryTotal HeckeOrdinarySites
universe r u v w a y

/-- Arthur's connected comparison on components, summed in both orders
and evaluated on ordinary spectral lifts. -/
def HeckeOrdinaryTotalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {N : Diagram.Parameters.{r,u,a} A} {R : N.Radii},
    D.Covers.{r,u,a,y} R → ∀ (P : HeckeOrdinarySites.Data.{r,u,v,w} D) (h : P.Hypotheses),
    Heights h → ∀ i, (Quasi A i → (A.site i).S.IsRelevant (A.site i).S.principal) →
    ∀ f : (D.X i).D.space, Conclusion (h := h) i f

end Langlands.Stabilization.Global
