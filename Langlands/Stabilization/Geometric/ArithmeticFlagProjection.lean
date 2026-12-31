import Langlands.Stabilization.Geometric.MeasuredPositionRows
import Langlands.Stabilization.Geometric.GlobalWeylTests
import Langlands.Stabilization.Geometric.UnipotentPositionTests

/-! # Arithmetic flag comparisons on the projected stable coordinate -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace Langlands.Stabilization.Geometric.CoefficientCase

open UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}}
    {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

namespace StableLevel

variable (R : StableLevel A p S) (q) (a : U.StableEntry)

/-- Principal datum and original orbital integrals at a single Levi. -/
structure PrincipalTest (ha : U.QuasiSplit a.1) (i : WithTop R.L.Index)
    (k : (R.X.atLevi i).I.Stable) where
  J : ArithmeticRow A (R.L.groupAt i) q U a.1 (U.trivial a.1 ha)
  group : J.D.datum.group = J.M.L.group
  identity : J.D.datum.s = 1
  l : J.model.Y.endoClasses J.places
  label : J.model.toDatum l = U.trivialClasses a.1 ha a.2
  e : J.model.Y.classes J.places ≃ (R.L.groupAt i).Z.unramifiedClasses (R.L.groupAt i).V S
  tests : (R.X.atLevi i).MeasuredTransfer k l e
  orbital : ∀ x, J.model.Y.weighted J.model.top J.places x = R.orbitalAt i (e x)

/-- The full group has no correction terms. A proper Levi uses the entry of
its recursion, with a comparison down to the depth of the supplied target. -/
def AtAdded : ∀ i, (R.X.atLevi i).I.Stable → Prop :=
  WithTop.recTopCoe
    (fun k => ∃ ha : U.QuasiSplit a.1 ∧ U.Unramified a.1,
      IsEmpty (U.Other a.1 ha.1) ∧ Nonempty (R.PrincipalTest q a ha.1 ⊤ k))
    (fun i k => ∃ W : R.X.StableParameters U, R.s = W.integral ∧
      ∃ c, W.entry i k = some c ∧
        U.profile (U.dimension a.1 + 1) a = U.profile (U.dimension a.1 + 1) c ∧
        ∀ hc : U.QuasiSplit c.1 ∧ U.Unramified c.1, Nonempty (R.PrincipalTest q c hc.1 i k))

variable {R q a} (hS : S = insert (Sum.inr q) A.V)

namespace Sources

variable (L : R.Sources)

include hS in
theorem arithmetic_parameter (d : L.Parameter) (h : R.AtAdded q a d.1 d.2.added) :
    R.ArithmeticAt q a U.byProfile (L.parameters.symm d) := by
  obtain ⟨x,rfl⟩ := L.parameters.surjective d
  rw [Equiv.symm_apply_apply]
  rcases x with x | ⟨i,x⟩
  · have he := congrArg Prod.snd (R.X.full.parameter_factors L.full x)
    change R.AtAdded q a ⊤ (R.X.full.parameter L.full x).added at h
    rw [show (R.X.full.parameter L.full x).added = _ from he] at h
    obtain ⟨ha,ht,⟨D⟩⟩ := h
    exact ⟨ha,ht,⟨hS,D.J,D.l,D.e,⟨D.tests⟩,D.orbital⟩,D.group,D.identity,D.label⟩
  · have he := congrArg Prod.snd ((R.X.sub i).parameter_factors (L.sub i) x)
    change R.AtAdded q a i ((R.X.sub i).parameter (L.sub i) x).added at h
    rw [show ((R.X.sub i).parameter (L.sub i) x).added = _ from he] at h
    obtain ⟨W,hw,c,hc,he,hm⟩ := h
    refine ⟨W,hw,c,hc,⟨_,Nat.lt_succ_self _,he⟩,fun h' => ?_⟩
    obtain ⟨D⟩ := hm h'
    exact ⟨⟨hS,D.J,D.l,D.e,⟨D.tests⟩,D.orbital⟩,D.group,D.identity,D.label⟩

variable {i : WithTop R.L.Index} (P : Distinguished (R := R) X i)
    (ht : (R.X.atLevi i).StableTensor)

def Distinguished.added (j : P.block.Index) : (R.X.atLevi i).I.Stable :=
  (P.rows.projectStable ht ⟨⟨⟨R.partAt i,j.val⟩,j.property.2⟩,R.partAt_unipotent i⟩).2

include hS in
theorem arithmetic_residual (j : P.block.Index) (h : R.AtAdded q a i (P.added ht j)) :
    R.ArithmeticAt q a U.byProfile (L.residualParameters.symm
      (L.residualFibreEquiv i ((P.matching L).index j)).val).val := by
  let Y := R.X.atLevi i
  let d := (P.matching L).index j
  let t := Y.fromLabel (L.lowerAt i) (R.partAt i) none d
  have e : Y.I.productE t.original t.added = d.val.val := by
    have g : Y.sourceImage (L.lowerAt i) t.datum t.label = some d.val.val :=
      Y.fromLabel_image (L.lowerAt i) (R.partAt i) none d
    rw [t.product]
    exact Option.some.inj (t.image.symm.trans g)
  have ep : (t.original,t.added) =
      ((P.rows.projectStable ht ⟨d.val,R.partAt_unipotent i⟩).1.val.val,P.added ht j) :=
    Y.I.productE_injective (e.trans (P.rows.projectStable_spec ht ⟨d.val,R.partAt_unipotent i⟩).symm)
  have hk : t.added = P.added ht j := (Prod.mk.inj ep).2
  suffices (L.residualParameters.symm (L.residualFibreEquiv i d).val).val =
      L.parameters.symm (L.fibreEquiv ⟨i,none⟩ d).val by
    rw [this]
    exact L.arithmetic_parameter hS ⟨i,t⟩ (hk.symm ▸ h)
  unfold residualFibreEquiv
  rw [Equiv.trans_apply]
  generalize L.fibreEquiv ⟨i,none⟩ d = x
  rcases x with ⟨⟨k,b⟩,g⟩
  obtain rfl : k = i := (Sigma.mk.inj g).1
  rfl

end Sources
end StableLevel

namespace IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} (ht : H.TestLaws R K)
    (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)

namespace Sources

def ProjectedFlag (q : FinitePlace F) (a : U.StableEntry) :
    ∀ (z : H.FlagPosition R K) (h : FlagData X z), (flagBlock z h).Index → Prop
  | .inl ⟨e,i⟩, h, j => (K e).AtAdded q a i (h.added (StableLevel.tensor_at (ht.stable e) i) j)
  | .inr i, h, j => R.AtAdded q a i (h.1.added (StableLevel.tensor_at (hs h.2) i) j)

theorem arithmetic_flag {a : U.StableEntry} (hS : S = insert (Sum.inr q) A.V) (L : H.Sources R K)
    (z : H.FlagPosition R K) (h : FlagData X z) (j : (flagBlock z h).Index)
    (hp : ProjectedFlag ht hs q a z h j) :
    H.ArithmeticFlag R K q U.byProfile a
      (L.flagParameters.symm (L.flagFibreEquiv z ((L.flagMatching z h).index j)).val) := by
  rcases z with ⟨e,i⟩ | i
  · exact StableLevel.Sources.arithmetic_residual (R := K e) (a := a) hS (L.aux e) h
      (StableLevel.tensor_at (ht.stable e) i) j hp
  · exact StableLevel.Sources.arithmetic_residual hS L.base h.1
      (StableLevel.tensor_at (hs h.2) i) j hp

end Sources

theorem OrbitPositions.Blocks.arithmetic_selected {a : U.StableEntry} {L : H.Sources R K}
    {D : H.OrbitPositions R K} (B : D.Blocks L X) (hS : S = insert (Sum.inr q) A.V)
    (z : D.E.GroupPositions) (i : (B.refData z.1.1).block.Index) (l : D.E.Label z.1.1)
    (hp : Sources.ProjectedFlag ht hs q a (D.group z) (B.flag z) ((B.group z).matching.index i)) :
    H.ArithmeticFlag R K q U.byProfile a (B.selection.flagAt z i l) :=
  Sources.arithmetic_flag ht hs hS L (D.group z) (B.flag z) _ hp

end IdentityAuxiliaries
end Langlands.Stabilization.Geometric.CoefficientCase
