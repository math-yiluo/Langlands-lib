import Langlands.Stabilization.Global.InducingSeries

/-! # Finite restriction of the standard character data -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe u i s h v w t o p y b l z

namespace InducingSeries

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {Q U : Submodule ℂ (H → ℂ)} {I : Type t} {T : I → LiftedTrace.{y} M Q}
  (A : InducingSeries.{t,y,b,l,z} T U) (S : Finset I)

private def blocks : Finset A.B :=
  Finset.univ.image (fun i : ↥S × A.Ω => (A.row i.1.val i.2).1)

private def lifts (a : A.B) : Finset (A.block a).total.extension :=
  Finset.univ.filter fun r => ∃ i : S, ∃ ω, A.row i.val ω = ⟨a,r⟩

private theorem mem_lifts (a : A.B) (r : (A.block a).total.extension) :
    r ∈ A.lifts S a ↔ ∃ i : S, ∃ ω, A.row i.val ω = ⟨a,r⟩ := by
  simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and]

private def restricted (a : A.B) : EssentialBlock where
  E := (A.block a).total.extension
  Z := (A.block a).total.Z
  central := (A.block a).total.central
  χ := (A.block a).total.χ
  selected := A.lifts S a
  essential r hr := by
    obtain ⟨i,ω,h⟩ := (A.mem_lifts S a r).mp hr
    have he := A.essential i.val ω
    rw [h] at he
    exact he
  distinct r hr s hs c h := by
    obtain ⟨i,ω,hi⟩ := (A.mem_lifts S a r).mp hr
    obtain ⟨j,ν,hj⟩ := (A.mem_lifts S a s).mp hs
    exact (A.distinct _ _ _ _ _ _ _ hi hj c h).2

private abbrev Selection := Σ a : A.blocks S, ↥(A.lifts S a.val)

private def rowAt (i : S) (ω : A.Ω) : A.Selection S :=
  ⟨⟨(A.row i.val ω).1, Finset.mem_image.mpr ⟨(i,ω),Finset.mem_univ _,rfl⟩⟩,
    ⟨(A.row i.val ω).2, (A.mem_lifts S _ _).mpr ⟨i,ω,rfl⟩⟩⟩

private def orbit (r : A.Selection S) : S :=
  ((A.mem_lifts S _ _).mp r.2.property).choose

private theorem belongs (i : S) (ω : A.Ω) : A.orbit S (A.rowAt S i ω) = i := by
  let r := A.rowAt S i ω
  obtain ⟨ν,hν⟩ : ∃ ν, A.row (A.orbit S r).val ν = ⟨r.1.val,r.2.val⟩ :=
    ((A.mem_lifts S _ _).mp r.2.property).choose_spec
  have hh : A.row i.val ω = ⟨r.1.val,r.2.val⟩ := rfl
  refine Subtype.ext (A.distinct _ _ _ _ _ _ _ hν hh 1 ?_).1
  change IsConj r.2.val (1 * r.2.val)
  rw [one_mul]

private abbrev Labels := Σ a : A.blocks S, (A.block a.val).Label

private def includeLabel (r : A.Labels S) : Σ a, (A.block a).Label := ⟨r.1.val,r.2⟩

private theorem includeLabel_injective : Function.Injective (A.includeLabel S) := by
  rintro ⟨⟨a,ha⟩,r⟩ ⟨⟨a',ha'⟩,r'⟩ h
  cases h
  rfl

private def constituents : Finset A.J :=
  Finset.univ.biUnion fun r : A.Labels S => (A.mult (A.includeLabel S r)).support

private theorem support_subset (r : A.Labels S) :
    (A.mult (A.includeLabel S r)).support ⊆ A.constituents S :=
  fun _ h => Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,h⟩

private def heads : A.Labels S ↪ ↥(A.constituents S) where
  toFun r := ⟨A.head (A.includeLabel S r), A.support_subset S r (Finsupp.mem_support_iff.mpr
    (by rw [A.diagonal]; exact one_ne_zero))⟩
  inj' _ _ h := A.includeLabel_injective S (A.head.injective (congrArg Subtype.val h))

private def model : StandardTraces.{t,z} M U ↥S where
  ideal := A.ideal
  J := ↥(A.constituents S)
  π j := A.π j.val
  core j := A.core j.val
  disjoint _ _ h := A.disjoint (fun he => h (Subtype.ext he))
  B := ↥(A.blocks S)
  block a := A.restricted S a.val
  head := A.heads S
  weight j := A.weight j.val
  mult a j := A.mult (A.includeLabel S a) j.val
  diagonal _ := A.diagonal _
  lower _ _ h hne := A.lower _ _ h (fun he => hne (Subtype.ext he))
  Ω := A.Ω
  action := A.action
  orbit := A.orbit S
  row := A.rowAt S
  belongs := A.belongs S

private theorem formula (r : A.Labels S) (f : U) :
    (A.block r.1.val).standard r.2 f = (A.model S).standard r f := by
  let g (j : A.J) := (A.mult (A.includeLabel S r) j : ℂ) * operatorTrace ((A.π j).act f)
  refine (A.composition _ _ f).trans ?_
  change ∑ j ∈ (A.mult (A.includeLabel S r)).support, g j = ∑ j : A.constituents S, g j.val
  refine (Finset.sum_subset (f := g) (A.support_subset S r) ?_).trans
    (Finset.sum_subtype _ (fun _ => Iff.rfl) g)
  intro j _ hj
  simp [g, Finsupp.notMem_support_iff.mp hj]

private def realize : (A.model S).Blocks.{t,z,y,b,l} (fun i => T i.val) where
  B a := A.block a.val
  label _ := Equiv.refl _
  lift _ r := r.val
  dual _ _ _ := rfl
  composition a r f := A.formula S ⟨a,r⟩ f
  symmetric := A.symmetric
  transport i ω := A.transport i.val ω

end InducingSeries

theorem inducingSeries : InducingSeriesStatement.{u,i,s,h,v,w,t,o,p,y,b,l,z} := by
  rintro F _ _ G _ W _ _ L a D A C P q e Y U ⟨R⟩ S
  exact ⟨U,R.model S,⟨R.realize S⟩⟩

end Langlands.Stabilization.Global
