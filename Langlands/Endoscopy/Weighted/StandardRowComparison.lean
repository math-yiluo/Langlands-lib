import Langlands.Endoscopy.Weighted.RowIdentification
import Langlands.Endoscopy.Weighted.StableTowerTransportProof
import Langlands.Endoscopy.Weighted.StandardTransfer

/-! # Comparing realizations of the standard Lie equation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe t a b i j k a' b' i' j' k'
variable {F : Type t} [Field F]

namespace LieDescentRow

/-- The identity chart uses the trivial conjugation and zero translation
of the height vertices. -/
def Identification.refl (A : LieDescentRow.{t,a,b,i,j,k} F) : Identification A A where
  scalar := rfl
  classes := Equiv.refl _
  factor _ _ := rfl
  coord _ c := {
    group := MulEquiv.refl _
    lie := LieEquiv.refl
    action := fun _ _ => rfl
    lattice := fun _ => Iff.rfl
    r := 1
    rational := ⟨LieEquiv.refl, fun x => (one_smul _ x).symm⟩
    point := one_smul _ _
    E := MeasurableEquiv.refl _
    quotient := fun g => congrArg (Quotient.mk _) (one_mul g).symm
    measure := MeasureTheory.MeasurePreserving.id _
    realMap := LinearEquiv.refl ℝ _
    volume := MeasureTheory.Measure.map_id.symm
    vertices := fun _ => ⟨0, by simp; rfl⟩ }

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem Identification.value_eq {A : LieDescentRow.{t,a,b,i,j,k} F}
    {B : LieDescentRow.{t,a',b',i',j',k'} F} (T : Identification A B) : A.value = B.value := by
  let _ := Fintype.ofFinite A.D.C
  let _ := Fintype.ofFinite B.D.C
  rw [← A.sum_term, ← B.sum_term]
  exact Fintype.sum_equiv T.classes _ _ fun c => (T.term_eq c).symm

end LieDescentRow

namespace StandardDiagram.Realization
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {D : BasedDatum.{0,0,0}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {α β ι κ : Type}
  {A : StandardDiagram.{0,0,0,0,0,0,0,0,0,0} ρ σ S M α ι}
  {B : StandardDiagram.{0,0,0,0,0,0,0,0,0,0} ρ σ S M β κ}
  (X : A.Realization.{a,b,i,j,k,0,t,0,0,0,0,0,0,0,0,0} π)
  (Y : B.Realization.{a',b',i',j',k',0,t,0,0,0,0,0,0,0,0,0} π)

/-- The ordinary row before multiplication by any group descent determinant. -/
def weightedRow (q : RegularParameter π ρ S) : LieDescentRow.{t,a,b,i,j,k} F :=
  ⟨X.ordinary.data (X.image q), X.ordinary.measures (X.image q), X.character q, 1⟩

/-- The ordinary input at an induced node before stable subtraction. -/
def nodeRow (q : RegularParameter π ρ S) (r : α) : LieDescentRow.{t,a,b,i,j,k} F :=
  ⟨(X.induced r).data ((A.restrict r).map q), (X.induced r).measures ((A.restrict r).map q),
    fun _ => 1, 1⟩

/-- Compare the elliptic parameters and their centre indices. On the
recursive towers compare the ordinary class data at related nodes. -/
structure Charts where
  lifts : ι ≃ κ
  levi : A.leviIndex = B.leviIndex
  ambient : ∀ s, A.ambientIndex s = B.ambientIndex (lifts s)
  related : α → β → Prop
  tree : A.tower.Matches B.tower related (fun _ _ => 1)
  root : ∀ s, related (A.node s) (B.node (lifts s))
  ordinary : ∀ q, LieDescentRow.Identification (X.weightedRow q) (Y.weightedRow q)
  induced : ∀ q r s, related r s → LieDescentRow.Identification (X.nodeRow q r) (Y.nodeRow q s)

namespace Charts

def refl : Charts X X where
  lifts := Equiv.refl _
  levi := rfl
  ambient _ := rfl
  related := Eq
  tree := by
    rintro r _ rfl
    exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  root _ := rfl
  ordinary _ := .refl _
  induced := by
    rintro q r _ rfl
    exact .refl _

variable {X Y} (T : Charts X Y) (q : RegularParameter π ρ S)

theorem stable_eq (r s) (h : T.related r s) : X.stable q r = Y.stable q s := by
  have he (m n) (hm : T.related m n) : X.trivial q m = 1 * Y.trivial q n := by
    have hh := (T.induced q m n hm).value_eq
    simpa only [nodeRow, LieDescentRow.value, one_mul, trivial, LieUnitFamily.value] using hh
  exact (StableTower.transport A.tower B.tower T.related (fun _ _ => 1) (X.trivial q)
    (Y.trivial q) T.tree he r s h).trans (one_mul _)

variable [Fintype ι] [Fintype κ]
include T in
theorem equation (h : Y.Equation q) : X.Equation q := by
  have he : X.weighted q = Y.weighted q := by
    simpa only [weightedRow, LieDescentRow.value, one_mul, weighted, LieUnitFamily.value]
      using (T.ordinary q).value_eq
  unfold Equation at h ⊢
  rw [he, h, T.levi]
  congr 1
  symm
  exact Fintype.sum_equiv T.lifts _ _ fun s => by rw [T.ambient, T.stable_eq q _ _ (T.root s)]

end Charts
end StandardDiagram.Realization
end Langlands.Endoscopy.Weighted
