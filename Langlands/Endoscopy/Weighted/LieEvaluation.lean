import Langlands.Endoscopy.Weighted.BarredLieRow
import Langlands.Endoscopy.Weighted.CentralProjection.DescentProjection
import Langlands.Endoscopy.Weighted.ProjectedToralPair
import Langlands.Endoscopy.Weighted.StableTowerTransportProof

/-! # Stable Lie evaluations in a central projection -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection

universe t v w i j k

/-- The ordinary Lie class sums, compatible measures and distinguished node
needed to evaluate a stable Lie integral. -/
structure LieEvaluation (F : Type t) [Field F] where
  α : Type
  tower : StableTower.{0,0} α
  data : α → LieSumData.{t,v,w,i,j,k} F
  measures : ∀ a, (data a).Measures
  root : α

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LieEvaluation

variable (L : LieEvaluation F)

def raw (a : L.α) : ℂ := (L.data a).value (L.measures a) (fun _ => 1)

def value : ℂ := LieSumData.stableValue L.tower L.data L.measures L.root

/-- Compare with another indexing of the subtraction by matching parameters
and comparing only trivial-character inputs. -/
def Presents {β : Type} (H : StableTower.{0,0} β) (J : β → ℂ) (b : β) : Prop :=
  ∃ R : L.α → β → Prop, L.tower.Matches H R (fun _ _ => 1) ∧ R L.root b ∧
    ∀ a c, R a c → L.raw a = J c

theorem value_eq {β : Type} {H : StableTower.{0,0} β} {J : β → ℂ} {b : β}
    (h : L.Presents H J b) : L.value = H.stable J b := by
  obtain ⟨R, hm, hr, hj⟩ := h
  have hs := StableTower.transport L.tower H R (fun _ _ => 1) L.raw J hm
    (fun a c hac => (hj a c hac).trans (one_mul _).symm) L.root b hr
  exact hs.trans (one_mul _)

end LieEvaluation

namespace BarredLieRow

variable {Γ : Type} [Group Γ] [Finite Γ] {B : BasedDatum.{0,0,0}}
  {D : EndoscopicLifts (DualTorus B)} {π : UnramifiedQuotient F Γ}
  {P : PlacedInduction B Γ D} (R : BarredLieRow.{t,v,w,i,j,k} π P)

/-- The evaluation of a particular lift uses the restricted argument at
each node and the actual measures in the realization. -/
def evaluation (q : D.inducedElliptic) : LieEvaluation.{t,v,w,i,j,k} F where
  α := R.α
  tower := R.A.tower
  data a := (R.X.induced a).data ((R.A.restrict a).map R.b)
  measures a := (R.X.induced a).measures ((R.A.restrict a).map R.b)
  root := R.A.node (R.index q)

theorem evaluation_value (q : D.inducedElliptic) :
    (R.evaluation q).value = R.stable q := rfl

end BarredLieRow

variable {E : Type t} [Field E] [ValuativeRel E] {K : ModelField E}
  {D A : BasedDatum.{0,0,0}} {f : SeparableClosure K.F →+* E}

/-- Match the two ordinary towers to the integral models for the central
isogeny, at the given toral argument and its derived component. -/
structure LieProjection (K : ModelField E) (f : SeparableClosure K.F →+* E)
    (Y : CoverProjection D A (SeparableClosure K.F)) (L M : LieEvaluation K.F) where
  base : f.comp (algebraMap K.F (SeparableClosure K.F)) = K.f.toRingHom
  W : ProjectionFamily.{0,0,t,0} K D (f.toAddMonoidHom.comp Y.value)
  component : W.initial.component = f.toAddMonoidHom.comp Y.derived
  original : ∀ h, L.Presents (W.A.tower h) W.originalValue ⟨Set.univ, Set.subset_univ _⟩
  cover : ∀ h, M.Presents (W.B.tower h) W.coverValue ⟨Set.univ, Set.subset_univ _⟩

namespace LieProjection

variable {Y : CoverProjection D A (SeparableClosure K.F)} {L M : LieEvaluation K.F}
  (P : LieProjection K f Y L M)

theorem value_eq (h : P.W.StableComparison) : L.value = M.value := by
  obtain ⟨ha, hb, hs⟩ := h
  exact (L.value_eq (P.original ha)).trans
    ((hs ha hb).2.1.trans (M.value_eq (P.cover hb)).symm)

end LieProjection

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme ValuativeRel Module
open scoped _root_.CategoryTheory.MonObj

/-- Common geometric origin of the two arguments. The first is positive
on every geometric character. The second comes from the covering part
of the solution of the toral descent equation with central part `z`. -/
structure ProjectionArgument (D G H : BasedDatum.{0,0,0}) (m : D.X →+ E) (b : H.X →+ E)
    (z : CenterTangent G E) (p : ℕ) where
  T : CommGroupScheme (Spec (CommRingCat.of E))
  x : lieKernel T.toGrp E
  positive : ∀ χ : characterLattice T,
    valuation E (Lie.characterValue χ x.val : DualNumber E).snd < 1
  eT : D.X ≃+ characterLattice T
  original : m = (torusEval x).comp eT.toAddMonoidHom
  Y : Type
  [add : AddCommGroup Y]
  [free : Module.Free ℤ Y]
  [finite : Module.Finite ℤ Y]
  Δ : Type
  [group : Group Δ]
  [finiteGroup : Finite Δ]
  ρ : Representation ℤ Δ Y
  faithful : Function.Injective ρ
  N : ℕ
  e : ℕ
  rank : finrank ℤ Y ≤ N
  ramification : 0 < e
  bound : N * e + 1 < p
  eM : ρ.dual.invariants ≃+ D.X
  eG : Dual ℤ ρ.invariants ≃+ G.X
  eH : H.X ≃+ Dual ℤ (corootLattice G)
  d : CoverTangent G E
  equation : descentMap ρ G eG (z, d) = m.comp eM.toAddMonoidHom
  barred : b = d.comp eH.toAddMonoidHom

namespace ProjectionArgument

theorem comparisons {D G H : BasedDatum.{0,0,0}} {m : D.X →+ E} {b : H.X →+ E}
    {z : CenterTangent G E} {p : ℕ}
    [CharP (IsLocalRing.ResidueField (valuation E).integer) p]
    (A : ProjectionArgument D G H m b z p) (hp : p.Prime)
    (proj : DescentProjectionStatement.{0,0,t,0,0,0})
    (W : ProjectionFamily.{0,0,t,0} K D m) (L : ProjectionFamily.{0,0,t,0} K H b) :
    W.StableComparison ∧ L.StableComparison := by
  obtain ⟨T, x, hx, eT, rfl, Y, Δ, ρ, hρ,
    N, e, hN, he, hbound, eM, eG, eH, d, hd, rfl⟩ := A
  have h := proj K T x p hp hx ρ hρ N e hN he hbound D G H eT eM eG eH
  have both := (h.2 (z, d) hd).2.2.2.2 W L
  exact ⟨both.1.2, both.2.2⟩

end ProjectionArgument
end Langlands.Endoscopy.Weighted
