import Langlands.Endoscopy.GeometricTransfer.KRegularRows
import Langlands.Endoscopy.SimultaneousTransfer.NormFamily
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.IdentityComponentRationalBaseChange

/-! # A uniform bound for the rational component index on norm rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer IdentityComponent
open private NormChart.pull_regular from Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap
open private NormChart.fixed_source_le from Langlands.Endoscopy.SimultaneousTransfer.NormFamily
open private adjointAt_geometric from Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
open private LeviDescent.fixed_comap from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

universe u
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  {α : G ≅ G} {θ : H ≅ H} {p q : rationalPoints G}
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure k)
local notation "up" => baseChangeBasePoint (toAlgebraicClosure k)

/-- Component count of the full centralizer after passage to an algebraic closure. -/
def geometricIndex (m : RegularModel α p) : ℕ :=
  Nat.card (RationalComponentQuotient ((bc).obj m.Z))

theorem index_le_geometricIndex (m : RegularModel α p) :
    componentIndex (neutralPoints m.i) ((rationalTwist α).centralizer p) ≤ geometricIndex m := by
  obtain ⟨_, _, ⟨e⟩⟩ := schemeCentralizer G α p m.Z m.i m.represents
  unfold componentIndex geometricIndex
  rw [Nat.card_congr e]
  exact Nat.card_le_card_of_injective _
    (rationalComponentBaseChange_injective m.Z (algebraMap k (AlgebraicClosure k)))

private theorem geometric_model (m : RegularModel α p)
    (a : RegularModel (geometricTwist α) (up G p)) : Nonempty ((bc).obj m.Z ≅ a.Z) := by
  have h : (endomorphismFixedSubgroup (adjointAt (geometricTwist α) (up G p)).hom).IsRepresentedBy
      ((bc).map m.i) := by
    rw [adjointAt_geometric, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  exact ⟨h.isoOfIsRepresentedBy a.represents⟩

private theorem model_conj (m : RegularModel α p) (n : RegularModel α q)
    (x : rationalPoints G) (h : (rationalTwist α).conj x p = q) : Nonempty (m.Z ≅ n.Z) := by
  subst q
  have hr := m.represents.comp_iso (G.innerIso x).symm
  rw [Iso.symm_inv, LeviDescent.fixed_comap (G.innerIso x) _ _ (adjointAt_conj α x p).symm] at hr
  exact ⟨hr.isoOfIsRepresentedBy n.represents⟩

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private theorem chart_iso (N : NormChart α θ) (m : RegularModel α p) (n : RegularModel α q)
    {δ ε : rationalPoints H} (hp : N.Related δ p) (hq : N.Related ε q) : Nonempty (m.Z ≅ n.Z) := by
  obtain ⟨t, x, _, hx, _⟩ := hp
  obtain ⟨r, y, _, hy, _⟩ := hq
  obtain ⟨a⟩ := NormChart.pull_regular N t _ _ m hx
  obtain ⟨b⟩ := NormChart.pull_regular N r _ _ n hy
  have he := le_antisymm (NormChart.fixed_source_le N t r a) (NormChart.fixed_source_le N r t b)
  let e : a.Z ≅ b.Z := a.represents.isoOfIsRepresentedBy (i₂ := b.i) (by rw [he]; exact b.represents)
  obtain ⟨f⟩ := model_conj a m x hx
  obtain ⟨g⟩ := model_conj b n y hy
  exact ⟨f.symm ≪≫ e ≪≫ g⟩

/-- The parameter and both conjugators may vary, as may the target point. -/
theorem geometricIndex_eq (N : NormData α θ) (m : RegularModel α p) (n : RegularModel α q)
    {δ ε : rationalPoints H} (hp : N.Related δ p) (hq : N.Related ε q) :
    geometricIndex m = geometricIndex n := by
  obtain ⟨a⟩ := m.geometric
  obtain ⟨b⟩ := n.geometric
  obtain ⟨e⟩ := chart_iso N.chart a b hp hq
  obtain ⟨f⟩ := geometric_model m a
  obtain ⟨g⟩ := geometric_model n b
  exact Nat.card_congr (rationalComponentEquiv (f ≪≫ e ≪≫ g.symm)).toEquiv

/-- If no regular point matches, zero suffices. Otherwise use the geometric
component count at a single regular match. -/
theorem norm_index_bound (N : NormData α θ) : ∃ d : ℕ,
    ∀ (x : rationalPoints G) (m : RegularModel α x) (δ : rationalPoints H), N.Related δ x →
      componentIndex (neutralPoints m.i) ((rationalTwist α).centralizer x) ≤ d := by
  by_cases h : ∃ x, Nonempty (RegularModel α x) ∧ ∃ δ, N.Related δ x
  · obtain ⟨x, ⟨m⟩, δ, hx⟩ := h
    exact ⟨geometricIndex m, fun y n ε hy =>
      (index_le_geometricIndex n).trans_eq (geometricIndex_eq N n m hy hx)⟩
  exact ⟨0, fun x m δ hx => (h ⟨x, ⟨m⟩, δ, hx⟩).elim⟩

namespace KDiagram
open KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
attribute [local instance] KOrbital.indexFintype
variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E)

/-- A bound for all columns of all regular rows with one endoscopic index. -/
theorem columnIndex_bound (e : Z.E) : ∃ d : ℕ, ∀ (δ : (Z.rows R e).regular) (x : Column K),
    Z.inRow R ⟨e, δ⟩ x → columnIndex C x ≤ d := by
  classical
  have each (i : K.family.Index) : ∃ d : ℕ, ∀ (δ : (Z.rows R e).regular) (x : Regular (K.θ i)),
      Z.inRow R ⟨e, δ⟩ ⟨i, x⟩ → columnIndex C ⟨i, x⟩ ≤ d := by
    let := (C i).affine
    let := (C i).affineHom
    let := (C i).finiteType
    obtain ⟨d, hd⟩ := norm_index_bound (R e i).N
    refine ⟨d, fun δ x hx => ?_⟩
    have hm := ((R e i).R ⟨δ.val, δ.property i⟩).classes.mem ⟨x, hx⟩
    exact hd x.val ((C i).M.model x) _ hm.2.2
  choose d hd using each
  refine ⟨Finset.univ.sup d, ?_⟩
  rintro δ ⟨i, x⟩ hx
  exact (hd i δ x hx).trans (Finset.le_sup (f := d) (Finset.mem_univ i))

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
