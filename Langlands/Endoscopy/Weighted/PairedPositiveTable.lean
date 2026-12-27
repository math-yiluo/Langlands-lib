import Langlands.Endoscopy.Weighted.PositiveFaceMass
import Langlands.Endoscopy.Weighted.PairedSourceModelsProof
import Langlands.Endoscopy.Weighted.LocalAuxiliaryBlocks

/-! # Positive ordinary values on the full Levi interval -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Classical
open scoped ValuativeRel

universe u v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {D : BasedDatum.{a,b,c}} {σ : Γ →* D.datum.Aut}
  {S : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {R : Node S}
  {p : ℕ} [Fact p.Prime] [CharP F p]

namespace InducedBlocks.ClassModel
variable {B : InducedBlocks.{u,x,y} σ R e} {b : RegularParameter π σ S}
  (K : B.ClassModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} σ (B.datum.nodeAt A) e} (K' : B'.ClassModel b)

/-- Match two independently chosen standard models using positive coefficients. -/
def matchOfPositiveModel (hp : K.UsesPositive) (hp' : K'.UsesPositive)
    (hf : LocalFaceModelStatement.{u,v,a,b,c} π p) : K.Match A K' := by
  let P := K.embeddingOfModel A K' hf
  refine K.matchOfPositive A K' hp hp' P.ν P.zeros
    (P.face.faceIso K.pinning (A.contains.trans P.zeros.ge) P.correspond)
    (P.face.preservesLevi K.pinning (A.contains.trans P.zeros.ge) P.correspond) ?_
  intro χ
  rw [P.face.preservesLevi_hom, P.torus.restrict, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

end InducedBlocks.ClassModel

namespace RootInduction.NodeModel
variable (X : NodeModel π e σ R) (he : InvariantFrame σ e) (b : RegularParameter π σ S)

/-- Positive ordinary value on one induced system. -/
def positiveOrdinary : ℂ := X.U.family.value (X.datum.restrict.map b)
  (X.U.positiveCoeff (X.datum.restrict.map b))

private def positiveBlocks : InducedBlocks.{u,u,u} σ R e :=
  let Y := X.U.leviBlock X.normalized.integral.pinning X.C.leviDirections (X.datum.invariant he)
    (X.datum.restrict.map b) (X.U.positiveCoeff (X.datum.restrict.map b))
  ⟨X.datum, X.C.leviDirections, X.datum.invariant he, Y, Y⟩

private def positiveClassModel : (X.positiveBlocks he b).ClassModel b :=
  ⟨X.C, X.U, X.normalized.integral.pinning, X.normalized.standard,
    X.U.positiveCoeff (X.datum.restrict.map b), rfl⟩

/-- Any normalized model of the induced face computes the same positive value. -/
theorem positiveOrdinary_face (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    (A : X.C.invariantCut.Interval) (Y : NodeModel π e σ (X.datum.nodeAt A)) :
    Y.positiveOrdinary b = (X.U.leviBlock X.normalized.integral.pinning X.C.leviDirections
      (X.datum.invariant he) (X.datum.restrict.map b)
      (X.U.positiveCoeff (X.datum.restrict.map b))).value A := by
  unfold positiveOrdinary
  rw [← Y.U.leviBlock_value_top Y.normalized.integral.pinning Y.C.leviDirections
    (Y.datum.invariant he)]
  exact (InducedBlocks.ClassModel.matchOfPositiveModel
    (B := X.positiveBlocks he b) (B' := Y.positiveBlocks he b) (b := b)
    (X.positiveClassModel he b) A (Y.positiveClassModel he b) rfl rfl hf).value

end RootInduction.NodeModel

namespace StableLieFamily
variable {h : IsLevi D σ S} (L : StableLieFamily h π e)
  (hi : ∀ i, (L.Ui i).Normalized) (hd : LeviDirections σ S) (he : InvariantFrame σ e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (b : RegularParameter π σ S)

/-- Keep the specified models in the original row and choose normalized
models for the additional root systems used at proper Levis. -/
def positiveModel (N : hd.cut.Interval) (R : Node S)
    (hr : (hd.cut.cuts (trivial h)).Admits N R) : NodeModel π e σ R :=
  if hN : N = ⊤ then
    let i : (trivial h).Row := ⟨R, by
      rw [← (hd.cut.cuts (trivial h)).admits_top, ← hN]
      exact hr⟩
    ⟨L.A i, L.Ci i, L.Ui i, hi i⟩
  else (nodeModel_nonempty hr π e (hd.chamber h) p hw hg).some

/-- Extend the positive row across the interval, by zero at unused nodes. -/
def positiveTable (R : Node S) : ℂ :=
  if hr : ∃ N, (hd.cut.cuts (trivial h)).Admits N R then
    (L.positiveModel hi hd hw hg hr.choose R hr.choose_spec).positiveOrdinary b
  else 0

include he in
theorem positiveTable_at {N : hd.cut.Interval} (hr : (hd.cut.cuts (trivial h)).Admits N R) :
    L.positiveTable hi hd hw hg b R = (L.positiveModel hi hd hw hg N R hr).positiveOrdinary b := by
  have hex : ∃ N, (hd.cut.cuts (trivial h)).Admits N R := ⟨N, hr⟩
  rw [positiveTable, dite_eq_left hex]
  have hn := hd.cut.admits_unique he hex.choose_spec hr
  subst N
  rfl

include he in
theorem positiveTable_top (i : (trivial h).Row) :
    L.positiveTable hi hd hw hg b i.val = L.positiveRow b i := by
  have hr : (hd.cut.cuts (trivial h)).Admits ⊤ i.val := by
    rw [(hd.cut.cuts (trivial h)).admits_top]
    exact i.property
  rw [L.positiveTable_at hi hd he hw hg b hr, positiveModel, dite_eq_left rfl]
  rfl

theorem positiveTable_face (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    {N : hd.cut.Interval} (hr : (hd.cut.cuts (trivial h)).Admits N R) :
    let X := L.positiveModel hi hd hw hg N R hr
    ∀ A : X.C.invariantCut.Interval,
      L.positiveTable hi hd hw hg b (X.datum.nodeAt A) =
        (X.U.leviBlock X.normalized.integral.pinning X.C.leviDirections (X.datum.invariant he)
          (X.datum.restrict.map b) (X.U.positiveCoeff (X.datum.restrict.map b))).value A := by
  intro X A
  rw [L.positiveTable_at hi hd he hw hg b (X.datum.nodeAt_admits hd.cut (trivial h) he hr A)]
  exact X.positiveOrdinary_face he b hf A _

end StableLieFamily
end Langlands.Endoscopy.Weighted
