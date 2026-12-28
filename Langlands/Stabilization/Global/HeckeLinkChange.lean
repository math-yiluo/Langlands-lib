import Langlands.Stabilization.Global.HeckeLinkEvaluation

/-! # Ordinary comparison with independent changes of auxiliary group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeAuxiliaryRead
universe w u
variable {F : Type} [Field F] [NumberField F]
  {Idx : Type u} {A : Diagram.{w,u} F Idx} (D : HeckeDiagram A) (i : Idx)
  (c : ProperClass (A.site i).S)

/-- Compare one ordinary link with a second transfer setup over its realization.
Only the first transfer has to be read on the original finite levels. -/
structure Refinement where
  base : Chart (A.link i c).transfer (D.X (A.next i c))
  compatible : Compatible (A.link i c) base (D.C (A.next i c))
  Id : Type u
  diagram : Diagram.{w,u} F Id
  data : HeckeDiagram diagram
  j : Id
  quasi : (diagram.site j).S.G.toMultipleGroup.IsQuasiSplit
  setup : TransferSetup (A.link i c).rep.realization (A.site i).data.ζ
  E : TransferData (setup.withSource (A.link i c).setup.sourceLevels)
  inputs : E.Hypotheses
  chart : Chart E (data.X j)
  m : setup.aux.Map (A.link i c).setup.aux
  op : TransferSetup.WeightedPullback (T := (A.link i c).setup) (T' := setup) m
  comparison : (A.link i c).transfer.AuxiliaryComparison (T' := setup) E
    Realization.Auxiliary.stronglyRegularStatement op
  weight : Weight op chart

namespace Refinement
variable {D i c} (R : Refinement D i c)

abbrev Test := R.E.stable.family.Test R.E.indices

def change : HeckeTwist (D.X (A.next i c)) (R.data.X R.j) :=
  twist R.comparison (A.link i c).valid.transfer R.inputs R.base R.chart R.weight

structure Valid (t : ℝ) : Prop where
  finer : R.data.Inputs
  compare : HeckeDiagram.Change D R.data t (A.next i c) R.j R.change

def lift (g : Target (A.link i c)) : R.Test :=
  (R.comparison.target (A.link i c).valid.transfer R.inputs).adelic
    (A.link i c).transfer.indices R.E.indices g

def Matches (x : (A.site i).Test) (g : R.Test) : Prop :=
  ∃ f : Source (A.link i c), Represents (A.link i c) x f ∧
    IsTransfer R.E (R.comparison.source.adelic (A.link i c).transfer.indices R.E.indices f) g

def eval (t : ℝ) (g : R.Test) : ℂ := R.data.residual R.j t (R.chart.read g)

theorem lifted {x : (A.site i).Test} {f : Source (A.link i c)} {g : Target (A.link i c)}
    (hf : Represents (A.link i c) x f) (hg : IsTransfer (A.link i c).transfer f g) :
    R.Matches x (R.lift g) ∧ R.chart.read (R.lift g) = R.change.pull (R.base.read g) :=
  ⟨⟨f, hf, R.comparison.adelic (A.link i c).valid.transfer R.inputs hg⟩,
    pull R.comparison (A.link i c).valid.transfer R.inputs R.base R.chart R.weight g⟩

theorem exists_match (x : (A.site i).Test) : ∃ g, R.Matches x g := by
  obtain ⟨_, g, hf, hg⟩ := exists_pair (A.link i c) x
  exact ⟨R.lift g, (R.lifted hf hg).1⟩

theorem term_eq (h : D.Inputs) {t : ℝ} (ht : 0 ≤ t) (hr : R.Valid t)
    {x : (A.site i).Test} {g : R.Test} (hg : R.Matches x g) :
    A.transferred i c t x = R.eval t g := by
  obtain ⟨f, hf, hg⟩ := hg
  obtain ⟨b, hb⟩ := (A.link i c).transfer.exists_transfer (A.link i c).valid.transfer f
  exact (term D i t c (conditions D i t h ht) R.base R.compatible hf hb).trans
    (residual R.comparison (A.link i c).valid.transfer R.inputs h hr.finer R.quasi
      R.base R.chart R.weight t ht hr.compare hb hg)

theorem independent (R' : Refinement D i c) (h : D.Inputs) {t : ℝ} (ht : 0 ≤ t)
    (hr : R.Valid t) (hr' : R'.Valid t) {x : (A.site i).Test} {g : R.Test} {g' : R'.Test}
    (hg : R.Matches x g) (hg' : R'.Matches x g') : R.eval t g = R'.eval t g' :=
  (R.term_eq h ht hr hg).symm.trans (R'.term_eq h ht hr' hg')

end Refinement

variable (A) in
/-- Vanishing on the orbital quotient, independent of the discrete traces. -/
def Bounds (x : (A.site i).Test) (s : Finset (ProperClass (A.site i).S)) : Prop :=
  ∀ c, c ∉ s → (A.link i c).valid.transferMap x = 0

variable (A) in
theorem bounded (x : (A.site i).Test) : ∃ s, Bounds A i x s := by
  obtain ⟨V,hv,hd,hx⟩ := A.support i x
  let := A.finite F (A.site i).S V hv hd
  let s := Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := V))
  have hs : (Subtype.val ⁻¹' s : Set (ProperClass (A.site i).S)).Finite :=
    (Set.finite_range _).preimage Subtype.val_injective.injOn
  refine ⟨hs.toFinset, ?_⟩
  exact fun c hc => hx c (fun he => hc (hs.mem_toFinset.mpr he))

variable (A) in
theorem outside {x : (A.site i).Test} {s : Finset (ProperClass (A.site i).S)}
    (hs : Bounds A i x s) (hc : c ∉ s) (t : ℝ) : A.transferred i c t x = 0 := by
  change A.stable _ (A.link i c).target_quasi (t + (A.link i c).shift)
    ((A.link i c).valid.representative x) = 0
  rw [(A.link i c).valid.representative_zero (hs c hc), map_zero]

variable (h : D.Inputs) {t : ℝ} (ht : 0 ≤ t)
  (ho : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → HeckeDiagram.Comparison A i t)

include ho in
private theorem ordinary : A.endoscopic i t = (A.site i).ordinary t := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · exact A.endoscopic_quasi i hq t
  obtain ⟨W,hW⟩ := ho hq
  exact (A.endoscopic_eq_iff_above i t W).mpr hW

include h ht ho in
/-- Only the classes in the finite bound require a choice of finer group. -/
theorem finite_eq (f : (D.X i).D.space) {s : Finset (ProperClass (A.site i).S)}
    (hs : Bounds A i ((D.C i).extend f) s) (R : ∀ c : s, Refinement D i c.val)
    (hr : ∀ c, (R c).Valid t) (g : ∀ c, (R c).Test)
    (hg : ∀ c, (R c).Matches ((D.C i).extend f) (g c)) :
    (D.C i).invariant t f =
      (∑ c : s, ((A.site i).S.iota c.val.val : ℂ) * (R c).eval t (g c)) +
      if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then D.residual i t f else 0 := by
  let x := (D.C i).extend f
  have hsub : Function.support (fun c : ProperClass (A.site i).S =>
      ((A.site i).S.iota c.val : ℂ) * A.transferred i c t x) ⊆ (s : Set _) := by
    intro c hc
    exact Classical.byContradiction fun he => hc (mul_eq_zero.mpr (.inr (outside A i c hs he t)))
  have he : A.proper i t x = ∑ c : s, ((A.site i).S.iota c.val.val : ℂ) * (R c).eval t (g c) := by
    refine (((hasSum_subtype_iff_of_support_subset hsub).2 (A.proper_hasSum i t x)).congr_fun
      ?_).unique (hasSum_fintype _)
    intro c
    exact congrArg (((A.site i).S.iota c.val.val : ℂ) * ·)
      ((R c).term_eq h ht (hr c) (hg c)).symm
  change (A.site i).ordinary t x = _
  rw [← ordinary i ho, Diagram.endoscopic, LinearMap.add_apply, he]
  split_ifs <;> rfl

include h ht ho in
theorem refined_sum
    (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
    (hi : ∀ a, IsSelf (A.site i).S a → (A.site i).S.iota a = 1)
    (f : (D.X i).D.space) (R : ∀ c, Refinement D i c) (hr : ∀ c, (R c).Valid t)
    (g : ∀ c, (R c).Test) (hg : ∀ c, (R c).Matches ((D.C i).extend f) (g c)) :
    HasSum (fun a => ((A.site i).S.iota a : ℂ) *
      full (fun c => (R c).eval t (g c)) (D.residual i t f) a) ((D.C i).invariant t f) := by
  have hs := A.endoscopic_hasSum i hp hi t ((D.C i).extend f)
  rw [ordinary i ho, Diagram.evaluation] at hs
  have he : (fun c => A.transferred i c t ((D.C i).extend f)) = fun c => (R c).eval t (g c) :=
    funext fun c => (R c).term_eq h ht (hr c) (hg c)
  rw [he] at hs
  exact hs

end Langlands.Stabilization.Global.HeckeAuxiliaryRead

namespace Langlands.Stabilization.Global
open HeckeAuxiliaryRead
universe w u

/-- Component comparison, uniform finite support and independence for
separately refined auxiliary groups and unrelated choices of transfer. -/
def HeckeLinkChangeStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
    (D : HeckeDiagram A) (i : Idx), D.Inputs → ∀ f : (D.X i).D.space,
    let x := (D.C i).extend f
    (∀ c (R : Refinement D i c), (∃ g, R.Matches x g) ∧
      (∀ a b, Represents (A.link i c) x a → IsTransfer (A.link i c).transfer a b →
        R.Matches x (R.lift b) ∧ R.chart.read (R.lift b) = R.change.pull (R.base.read b)) ∧
      ∀ (R' : Refinement D i c) (t : ℝ), 0 ≤ t → R.Valid t → R'.Valid t →
        ∀ g g', R.Matches x g → R'.Matches x g' → R.eval t g = R'.eval t g') ∧
    (∃ s : Finset (ProperClass (A.site i).S), Bounds A i x s ∧
      (∀ c, c ∉ s → ∀ (R : Refinement D i c) (t : ℝ), 0 ≤ t → R.Valid t →
        ∀ g, R.Matches x g → R.eval t g = 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → HeckeDiagram.Comparison A i t) →
        ∀ (R : ∀ c : s, Refinement D i c.val), (∀ c, (R c).Valid t) →
        ∀ g : ∀ c, (R c).Test, (∀ c, (R c).Matches x (g c)) →
          (D.C i).invariant t f =
            (∑ c : s, ((A.site i).S.iota c.val.val : ℂ) * (R c).eval t (g c)) +
            if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then D.residual i t f else 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → HeckeDiagram.Comparison A i t) →
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit →
        (A.site i).S.IsEllipticRelevant (A.site i).S.principal) →
      (∀ a, IsSelf (A.site i).S a → (A.site i).S.iota a = 1) →
      ∀ R : ∀ c, Refinement D i c, (∀ c, (R c).Valid t) →
      ∀ g : ∀ c, (R c).Test, (∀ c, (R c).Matches x (g c)) →
        HasSum (fun a => ((A.site i).S.iota a : ℂ) *
          full (fun c => (R c).eval t (g c)) (D.residual i t f) a) ((D.C i).invariant t f)

end Langlands.Stabilization.Global
