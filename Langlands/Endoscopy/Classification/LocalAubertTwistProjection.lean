import Langlands.Endoscopy.Classification.LocalAubertTwistImage

/-! Comparison on generating connected tests and normalized ordered rows. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
universe u v w i g r o a l t b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {D T : B.Transfers.{u,v,w,i,g,r,o,a}} {M : Multiset B.C.Block}

namespace Side.TwistRows.StableValues
variable {p q : B.Side x M} {Y : p.TwistRows.{u,v,w,i,g,r,o,a,l} q D}
    {I : Type g} {row : I → (B.group q.key).ConjugacyRow}
    {Z : q.PrincipalChart.{u,v,w,i,g,r,o,a,b,b,d} D row} (V : Y.StableValues Z)

/-- At each generating connected test one stable class realizes the
principal comparison and the specified ordered orbital evaluations. -/
structure Generators where
  tests : Set (SchwartzBruhat (connected (B.group p.key)).X)
  span : Submodule.span ℂ tests = ⊤
  ordered : I → Distribution (connected (B.group p.key)).X
  projection : Z.A.LocalProjection
  samples : ∀ h ∈ tests, ∃ y, Z.A.Conditions y ∧
    (∀ R : Y.source, R.val.stableForm h = (Y.ratio R : ℂ) * V.read R y) ∧
    ∀ δ, ordered δ h = Z.read δ y

variable {V} (S : V.Generators)

theorem Generators.realize (h : SchwartzBruhat (connected (B.group p.key)).X) :
    ∃ y, Z.A.Conditions y ∧
      (∀ R : Y.source, R.val.stableForm h = (Y.ratio R : ℂ) * V.read R y) ∧
      ∀ δ, S.ordered δ h = Z.read δ y := by
  have mem : h ∈ Submodule.span ℂ S.tests := by rw [S.span]; exact Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem h hh => exact S.samples h hh
  | zero =>
    refine ⟨0,(S.projection _).mp (Submodule.zero_mem _),?_,?_⟩ <;> simp
  | add h k _ _ ih ik =>
    obtain ⟨y,hy,ry,oy⟩ := ih
    obtain ⟨z,hz,rz,oz⟩ := ik
    refine ⟨y+z,(S.projection _).mp (Submodule.add_mem _ ((S.projection _).mpr hy)
      ((S.projection _).mpr hz)),?_,?_⟩
    · intro R
      rw [map_add,map_add,ry,rz,mul_add]
    · intro δ
      rw [map_add,map_add,oy,oz]
  | smul c h _ ih =>
    obtain ⟨y,hy,ry,oy⟩ := ih
    refine ⟨c • y,(S.projection _).mp (Submodule.smul_mem _ c ((S.projection _).mpr hy)),?_,?_⟩
    · intro R
      rw [map_smul,map_smul,ry,smul_eq_mul,smul_eq_mul,mul_left_comm]
    · intro δ
      rw [map_smul,map_smul,oy]

abbrev Generators.value (δ : I) (h : B.S.ConnectedTest p.factor.param.group) :=
  S.ordered δ (restrict (B.group p.key) (p.atKey rfl h).val)

theorem Generators.factor (h : B.S.ConnectedTest p.factor.param.group) :
    ∃ y, Z.A.Conditions y ∧ V.Compatible h y ∧ ∀ δ, S.value δ h = Z.read δ y :=
  S.realize (restrict (B.group p.key) (p.atKey rfl h).val)

end Side.TwistRows.StableValues

namespace Orbital.Atlas
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (A : Atlas k T) {q : B.Choice T.transfer x s} (C : Charts k T q)

/-- The same linear combination of normalized equations compares the
full source and the stable product on each regular row. -/
structure TwistProjection where
  original : Charts k T (T.choice x s)
  installed : original.atlas = A
  rows : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,b,d} A.table x s
  pos : q.pos.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).pos A.table
  neg : q.neg.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).neg A.table
  posValues : pos.StableValues rows.pos
  negValues : neg.StableValues rows.neg
  left : posValues.Generators
  right : negValues.Generators
  project : rows.O.Regular → (C.ord.m.N.rows C.ord.m.E → ℂ) →ₗ[ℂ] ℂ
  source : ∀ δ f, B.S.Support (B.P x) s f →
    rows.rows f δ = project δ (fun j => (C.ord.m.A.matching C.ord.m.X.d C.ord.m.conv
      C.ord.m.reps).row j (C.ord.source f))
  target : ∀ δ (h : (B.endoscopic q).Tests),
    project δ (fun j => (C.ord.m.S.tests C.ord.m.conv).orbital j.val
      (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val))) =
        left.value δ h.1 * right.value δ h.2

variable {A C} (Y : A.TwistProjection.{u,v,w,i,g,r,o,a,l,t,b,d} C)

def TwistProjection.image : A.TwistImage.{u,v,w,i,g,r,o,a,l,t,b,d} C where
  original := Y.original
  installed := Y.installed
  rows := Y.rows
  pos := Y.pos
  neg := Y.neg
  posValues := Y.posValues
  negValues := Y.negValues
  posProjection := Y.left.projection
  negProjection := Y.right.projection
  compare := by
    intro f hf h hm
    obtain ⟨p,hp,sp,op⟩ := Y.left.factor h.1
    obtain ⟨n,hn,sn,on'⟩ := Y.right.factor h.2
    refine ⟨p,n,hp,hn,sp,sn,?_⟩
    intro δ
    have eq := (C.ord.m.equations_iff _ _).mpr hm
    exact (Y.source δ f hf).trans ((congrArg (Y.project δ) (funext eq).symm).trans
      ((Y.target δ h).trans (congrArg₂ (· * ·) (op δ) (on' δ))))

include Y in
theorem TwistProjection.linked : A.Linked C := Y.image.linked

end Orbital.Atlas
end Langlands.Endoscopy.Classification.PacketTable
