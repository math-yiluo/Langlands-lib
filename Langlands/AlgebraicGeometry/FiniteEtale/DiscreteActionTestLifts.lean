import Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionRealization
import Langlands.AlgebraicGeometry.FiniteEtale.TestFixedFiberEquivalence

/-! # Connected tests of the scheme realizing geometric monodromy -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped FintypeCatDiscrete

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] {s : Spec (.of Ω) ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {X : Type u} [MulAction (FundamentalGroup s hs) X]

/-- Inverse transport along a path intertwines monodromy with conjugation by
the inverse path. -/
theorem fiberPath_inv_smul {Ω' : Type u} [Field Ω'] {t : Spec (.of Ω') ⟶ S}
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (g : FundamentalGroup t ht) (Y : Cover S) (y : Fiber t Y) :
    p.inv.app Y (g • y) = Aut.autMulEquivOfIso p.symm g • p.inv.app Y y := by
  change p.inv.app Y (g.asIso.hom.app Y y) =
    p.inv.app Y (g.asIso.hom.app Y (p.hom.app Y (p.inv.app Y y)))
  have he := ConcreteCategory.congr_hom (p.inv_hom_id_app Y) y
  change p.hom.app Y (p.inv.app Y y) = y at he
  rw [he]

namespace DiscreteActionRealization

variable (R : DiscreteActionRealization s hs X)

private abbrev testMap {T Q : Scheme.{u}} (c : Q ⟶ T) {b : T ⟶ S} {d : Q ⟶ S}
    (hd : c ≫ b = d) : Over.mk d ⟶ Over.mk b :=
  Over.homMk (U := Over.mk d) (V := Over.mk b) c hd

/-- The value of a scheme map into the realization at a geometric point of its test. -/
def testValue {T : Scheme.{u}} (b : T ⟶ S) {Ω' : Type u} [Field Ω']
    (z : Spec (.of Ω') ⟶ T) {t : Spec (.of Ω') ⟶ S} (hz : z ≫ b = t)
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (k : Over.mk b ⟶ R.over) : X :=
  R.pointEquiv p (testMap z hz ≫ k)

/-- Evaluation of a map into one summand uses the inverse path on that cover's fibre. -/
theorem testValue_joinHom {T : Scheme.{u}} (b : T ⟶ S) {Ω' : Type u} [Field Ω']
    (z : Spec (.of Ω') ⟶ T) {t : Spec (.of Ω') ⟶ S} (hz : z ≫ b = t)
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (j : R.Index) (k : Over.mk b ⟶ (R.coverAt j).obj) :
    R.testValue b z hz p (R.joinHom j k) =
      R.fiberEquiv ⟨j, p.inv.app (R.coverAt j) (testMap z hz ≫ k)⟩ := by
  have he : testMap z hz ≫ R.joinHom j k = R.joinHom j (testMap z hz ≫ k) :=
    Over.OverMorphism.ext (Category.assoc _ _ _).symm
  exact (congrArg (R.pointEquiv p) he).trans (R.pointEquiv_joinHom p j _)

/-- Evaluation on a pulled-back test map is evaluation at the image point. -/
theorem testValue_comp {T Q : Scheme.{u}} (b : T ⟶ S) (c : Q ⟶ T) {d : Q ⟶ S}
    (hd : c ≫ b = d) {Ω' : Type u} [Field Ω'] (z : Spec (.of Ω') ⟶ Q)
    {t : Spec (.of Ω') ⟶ S} (hz : z ≫ d = t)
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (k : Over.mk b ⟶ R.over) :
    R.testValue d z hz p (testMap c hd ≫ k) =
      R.testValue b (z ≫ c) ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) hd).trans hz)) p k :=
  congrArg (R.pointEquiv p) (Over.OverMorphism.ext (Category.assoc _ _ _).symm)

/-- Moving the point on a connected test and appending the pushed path leaves
the value of a test map in the reference fibre unchanged. -/
theorem testValue_pathPushforward {T : Scheme.{u}} [ConnectedSpace T] (b : T ⟶ S)
    {Ω' Ω'' : Type u} [Field Ω'] [Field Ω'']
    (z : Spec (.of Ω') ⟶ T) (w : Spec (.of Ω'') ⟶ T)
    {hz : ∀ Y : Cover T, Finite (Fiber z Y)} {hw : ∀ Y : Cover T, Finite (Fiber w Y)}
    (hz' : ∀ Y : Cover S, Finite (Fiber (z ≫ b) Y)) (hw' : ∀ Y : Cover S, Finite (Fiber (w ≫ b) Y))
    (p : fiberFunctor s hs ≅ fiberFunctor (z ≫ b) hz') (q : fiberFunctor z hz ≅ fiberFunctor w hw)
    (k : Over.mk b ⟶ R.over) :
    R.testValue b w rfl (p ≪≫ pathPushforward b hz' hw' q) k = R.testValue b z rfl p k := by
  obtain ⟨⟨j, l⟩, rfl⟩ := (R.homSumEquiv b).symm.surjective k
  change R.testValue b w rfl (p ≪≫ pathPushforward b hz' hw' q) (R.joinHom j l) =
    R.testValue b z rfl p (R.joinHom j l)
  rw [R.testValue_joinHom, R.testValue_joinHom]
  let Y := R.coverAt j
  let e := pathPushforward b hz' hw' q
  have he : e.hom.app Y (testMap z (rfl : z ≫ b = z ≫ b) ≫ l) = testMap w (rfl : w ≫ b = w ≫ b) ≫ l :=
    pathPushforward_testFiberPoint b hz' hw' q l
  have hh : e.inv.app Y (testMap w (rfl : w ≫ b = w ≫ b) ≫ l) = testMap z (rfl : z ≫ b = z ≫ b) ≫ l := by
    rw [← he]
    exact ConcreteCategory.congr_hom (e.hom_inv_id_app Y) _
  exact congrArg (fun y : Fiber (z ≫ b) Y => R.fiberEquiv ⟨j, p.inv.app Y y⟩) hh

variable {T : Scheme.{u}} [ConnectedSpace T] [IsLocallyNoetherian T]
  (b : T ⟶ S) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
  (z : Spec (.of Ω') ⟶ T) {t : Spec (.of Ω') ⟶ S} (hz : z ≫ b = t)
  (hfin : ∀ Y : Cover T, Finite (Fiber z Y)) {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (p : fiberFunctor s hs ≅ fiberFunctor t ht)

local notation "alpha" => fun g => Aut.autMulEquivOfIso p.symm (fundamentalGroupMap b z t hz hfin ht g)

private def sumFiberEquiv : (Σ j, Fiber t (R.coverAt j)) ≃ X :=
  (Equiv.sigmaCongrRight (fun j => (FintypeCat.equivEquivIso.symm (p.app (R.coverAt j))).symm)).trans
    R.fiberEquiv

omit [ConnectedSpace T] [IsLocallyNoetherian T] [IsAlgClosed Ω'] in
private theorem sumFiberEquiv_smul (g : FundamentalGroup z hfin) (v : Σ j, Fiber t (R.coverAt j)) :
    sumFiberEquiv R p ⟨v.1, fundamentalGroupMap b z t hz hfin ht g • v.2⟩ =
      alpha g • sumFiberEquiv R p v := by
  let Y := R.coverAt v.1
  change R.fiberEquiv ⟨v.1, p.inv.app Y (fundamentalGroupMap b z t hz hfin ht g • v.2)⟩ =
    alpha g • R.fiberEquiv ⟨v.1, p.inv.app Y v.2⟩
  rw [fiberPath_inv_smul, R.fiberEquiv_smul]

/-- On any connected locally noetherian test, maps to the realizing scheme
are exactly the original action elements fixed by the transported test group. -/
def testHomEquiv : (Over.mk b ⟶ R.over) ≃
    {x : X // ∀ g : FundamentalGroup z hfin, alpha g • x = x} := by
  let d (j : R.Index) := testHomFixedFiberEquiv b z t hz hfin ht (R.coverAt j)
  let E := sumFiberEquiv R p
  let Q (v : Σ j, Fiber t (R.coverAt j)) : Prop :=
    ∀ g, fundamentalGroupMap b z t hz hfin ht g • v.2 = v.2
  let e : (Σ j : R.Index, {y : Fiber t (R.coverAt j) // Q ⟨j, y⟩}) ≃
      {v : Σ j, Fiber t (R.coverAt j) // Q v} :=
    { toFun := fun v => ⟨⟨v.1, v.2.val⟩, v.2.property⟩
      invFun := fun v => ⟨v.val.1, ⟨v.val.2, v.property⟩⟩
      left_inv := by rintro ⟨_, _, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  refine (R.homSumEquiv b).trans ((Equiv.sigmaCongrRight d).trans (e.trans (E.subtypeEquiv ?_)))
  rintro ⟨j, y⟩
  constructor
  · intro hy g
    exact (sumFiberEquiv_smul R b z hz hfin p g ⟨j, y⟩).symm.trans
      (congrArg (fun w : Fiber t (R.coverAt j) => E ⟨j, w⟩) (hy g))
  · intro hy g
    have he := E.injective ((sumFiberEquiv_smul R b z hz hfin p g ⟨j, y⟩).trans (hy g))
    exact eq_of_heq (Sigma.ext_iff.mp he).2

/-- The comparison from maps to fixed elements is geometric evaluation. -/
theorem testHomEquiv_val (k : Over.mk b ⟶ R.over) :
    (R.testHomEquiv b z hz hfin p k).val = R.testValue b z hz p k := by
  let q := R.homSumEquiv b k
  let E := sumFiberEquiv R p
  let d := testHomFixedFiberEquiv b z t hz hfin ht (R.coverAt q.1)
  have he : R.joinHom q.1 q.2 = k := (R.homSumEquiv b).symm_apply_apply k
  have hval : (d q.2).val = testMap z hz ≫ q.2 :=
    Over.OverMorphism.ext (testHomFixedFiberEquiv_apply b z t hz hfin ht (R.coverAt q.1) q.2)
  change E ⟨q.1, (d q.2).val⟩ = _
  calc
    _ = E ⟨q.1, testMap z hz ≫ q.2⟩ :=
      congrArg (fun y : Fiber t (R.coverAt q.1) => E ⟨q.1, y⟩) hval
    _ = R.testValue b z hz p (R.joinHom q.1 q.2) := (R.testValue_joinHom b z hz p q.1 q.2).symm
    _ = _ := congrArg (R.testValue b z hz p) he

end DiscreteActionRealization

end Langlands.AlgebraicGeometry.FiniteEtale
