import Langlands.Endoscopy.Classification.LocalAubertMeasuredStable
import Langlands.Endoscopy.Classification.ResidualPrincipal

/-! Principal coordinates at an installed rational entry of an ordered factor. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u v w i g r o a t d

variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace Datum
variable (m : Datum k)

/-- For the ordinary extension, compactness over the projected group is
compact support on the group itself. -/
def ordinaryEquiv : (m.S.tests m.conv).Test ≃ₗ[ℂ] m.TargetTest where
  toFun f := by
    refine ⟨f.val, f.property.1, ?_⟩
    obtain ⟨K,hK,hf⟩ := f.property.2.2
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    exact m.ordinary.project x ▸ hf x hx
  invFun := Rational.test m.ordinary
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Use the same tests and normalized matching at the selected datum
of a simultaneous transfer diagram. -/
structure AtCoordinate (A : TransferCoordinate.{t,t,d}) : Prop where
  source : A.F.source = m.X.tests
  target : A.stable = m.S.tests m.conv
  same : HEq (A.m A.e) (m.A.matching m.X.d m.conv m.reps)

def testCast {P Q : Tests.{t,t}} (e : P = Q) : P.Test ≃ₗ[ℂ] Q.Test := by
  subst Q
  exact LinearEquiv.refl _ _

private theorem equations_cast {P P' Q Q' : Tests.{t,t}}
    {M : Matching P Q} {M' : Matching P' Q'} (ep : P = P') (eq : Q = Q') (h : HEq M M')
    (f : P.Test) (t : Q.Test) :
    (∀ j : M'.regular, Q'.orbital j.val (testCast eq t) = M'.row j (testCast ep f)) ↔
    ∀ j : M.regular, Q.orbital j.val t = M.row j f := by
  subst P' Q'
  cases eq_of_heq h
  rfl

variable {m} {A : TransferCoordinate.{t,t,d}} (c : m.AtCoordinate A)

theorem AtCoordinate.equations (f : A.F.source.Test) (t : A.stable.Test) :
    m.Equations (testCast c.source f) (m.ordinaryEquiv (testCast c.target t)) ↔
      ∀ j : (A.m A.e).regular, A.stable.orbital j.val t = (A.m A.e).row j f :=
  equations_cast c.source c.target c.same f t

end Datum

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {M : Multiset B.C.Block}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {U : Atlas k D}
    {q : B.Side x M} {I : Type g} {row : I → (B.group q.key).ConjugacyRow}
    {A : TransferCoordinate.{t,t,d}}

namespace Principal

variable {L H : LocalGroup.{g}} {θ : MulAut L.X}
    {P : Principal k L H θ} (c : P.m.AtCoordinate A)

/-- Change coordinates from the stable tests to the actual identity subgroup. -/
def connectedEquiv (P : Principal k L H θ) (c : P.m.AtCoordinate A) :
    A.stable.Test ≃ₗ[ℂ] SchwartzBruhat (connected H).X :=
  ((Datum.testCast c.target).trans P.m.ordinaryEquiv).trans (pullback P.group.toHomeomorph).symm

theorem target_eq (t : A.stable.Test) (h : SchwartzBruhat H.X)
    (e : restrict H h = P.connectedEquiv c t) :
    P.target h = P.m.ordinaryEquiv (Datum.testCast c.target t) := by
  rw [Principal.target, e]
  exact (pullback P.group.toHomeomorph).apply_symm_apply _

end Principal

namespace Atlas

/-- Read the diagram test at the key by extension by zero, then carry
it to the factor. -/
def factorTarget (q : B.Side x M) (h : SchwartzBruhat (connected (B.group q.key)).X) :
    B.S.ConnectedTest q.factor.param.group :=
  q.fromKey rfl ⟨SchwartzBruhat.extendZero (B.group q.key).identity.isOpen h,
    fun _ hz => SchwartzBruhat.extendZero_apply_of_not_mem _ h hz⟩

theorem restrict_factorTarget (h : SchwartzBruhat (connected (B.group q.key)).X) :
    restrict (B.group q.key) (q.atKey rfl (factorTarget q h)).val = h := by
  rw [factorTarget, Side.atKey_fromKey]
  exact Subtype.ext (funext fun z =>
    SchwartzBruhat.extendZero_apply_subtype (B.group q.key).identity.isOpen h z)

/-- The comparison of the ordered readings with stable orbitals need
only be made on compact open indicators of the connected subgroup. -/
structure FactorEntry (U : Atlas k D) (q : B.Side x M)
    (row : I → (B.group q.key).ConjugacyRow) (A : TransferCoordinate.{t,t,d}) where
  chart : Principal k (D.gl q.key).glGroup (B.group q.key) (D.gl q.key).twist
  installed : U.principal ⟨q.key,(D.gl q.key).principal⟩ = some chart
  coord : chart.m.AtCoordinate A
  point : I → A.stable.Index
  orbit : ∀ δ, ∀ h ∈ indicators Set.univ,
    (B.group q.key).orbital (row δ) (SchwartzBruhat.extendZero (B.group q.key).identity.isOpen h) =
      A.stable.orbital (point δ) ((chart.connectedEquiv coord).symm h)

namespace FactorEntry
variable (E : U.FactorEntry q row A)
variable [CharZero k]

abbrev tests := E.chart.connectedEquiv E.coord

theorem realizes (f : A.F.source.Test) (t : A.stable.Test) :
    (U.table.L q.key).matching (U.table.L q.key).principal
      (E.chart.source.symm (Datum.testCast E.coord.source f))
      (q.atKey rfl (factorTarget q (E.tests t))) ↔
      ∀ j : (A.m A.e).regular, A.stable.orbital j.val t = (A.m A.e).row j f := by
  change U.glRelation ⟨q.key,(D.gl q.key).principal⟩ _ _ ↔ _
  unfold Atlas.glRelation
  rw [E.installed]
  refine (E.chart.matches_iff _ _).trans ((E.chart.m.equations_iff _ _).symm.trans ?_)
  exact (iff_of_eq (congrArg₂ E.chart.m.Equations
    (E.chart.source.apply_symm_apply (Datum.testCast E.coord.source f))
    (Principal.target_eq E.coord t _ (restrict_factorTarget (E.tests t))))).trans
      (E.coord.equations f t)

omit [CharZero k] in
theorem read (δ : I) (t : A.stable.Test) :
    (B.group q.key).orbital (row δ) (q.atKey rfl (factorTarget q (E.tests t))).val =
      A.stable.eval (E.point δ) (A.stable.classOf t) := by
  let L := B.group q.key
  let R := (L.orbital (row δ)).comp (SchwartzBruhat.extendZero L.identity.isOpen)
  let S := (A.stable.orbital (E.point δ)).comp E.tests.symm.toLinearMap
  have eq : R = S := LinearMap.ext_on span_all_indicators (E.orbit δ)
  rw [factorTarget, Side.atKey_fromKey]
  change R (E.tests t) = A.stable.orbital (E.point δ) t
  rw [eq]
  exact congrArg (A.stable.orbital (E.point δ)) (E.tests.symm_apply_apply t)

/-- The principal chart for the installed transfer table itself. -/
def principal : q.PrincipalChart.{u,v,w,i,g,r,o,a,t,t,d} U.table row where
  A := A
  source f := E.chart.source.symm (Datum.testCast E.coord.source f)
  target t := factorTarget q (E.tests t)
  realizes := E.realizes
  read δ := A.stable.eval (E.point δ)
  orbital := E.read

/-- Only the point action of the symmetries remains to be identified
to obtain the coordinates for measured stable transport. -/
def coordinates (move : A.F.aut (A.F.top A.e) →
    (connected (B.group q.key)).X ≃ₜ* (connected (B.group q.key)).X)
    (act : ∀ σ h, A.stable.classOf (E.tests.symm (pullback (move σ).symm.toHomeomorph h)) =
      σ.val (A.stable.classOf (E.tests.symm h))) :
    E.principal.StableCoordinates where
  test := E.tests.toLinearMap
  atTarget t := restrict_factorTarget (E.tests t)
  lift := E.tests.symm.toLinearMap
  right := E.tests.apply_symm_apply
  move := move
  action := act

end FactorEntry
end Atlas
end Langlands.Endoscopy.Classification.PacketTable.Orbital
