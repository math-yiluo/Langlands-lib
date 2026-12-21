import Langlands.Endoscopy.GeometricTransfer.SupportedSum

/-! # Compatible parameters for the local orbital quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
namespace Langlands.Endoscopy.SimultaneousTransfer

open GeometricTransfer Langlands.GroupScheme
open scoped PointInstances

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : Type z} [TopologicalSpace T]
    {Y V : StableSpace F}

/-- Commutation on the auxiliary test spaces, including the multiplier. -/
theorem transition_cut (c : Transition Y.S V.S) (P : StableParameter Y.E T)
    (Q : StableParameter V.E T) (h : ∀ x, Q.value (c.base x) = P.value x)
    {U : Set T} (hu : IsClopen U) (f : Y.E.testSpace Y.S.χ) :
    c.tests (P.cut hu f) = Q.cut hu (c.tests f) := by
  apply Subtype.ext
  funext q
  obtain ⟨p, hp⟩ := c.exists_lift q
  rw [c.tests_apply _ hp]
  have he : Q.value (V.E.project q) = P.value (Y.E.project p) := by rw [← hp, h]
  have hq : q ∈ (Q.value ∘ V.E.project) ⁻¹' U ↔ P.value (Y.E.project p) ∈ U :=
    iff_of_eq (congrArg (· ∈ U) he)
  change (c.weight p q : ℂ) *
    ((P.value ∘ Y.E.project) ⁻¹' U).indicator f.val p =
    ((Q.value ∘ V.E.project) ⁻¹' U).indicator (c.tests f).val q
  by_cases hx : P.value (Y.E.project p) ∈ U
  · rw [indicator_of_mem (show p ∈ (P.value ∘ Y.E.project) ⁻¹' U from hx),
      indicator_of_mem (hq.mpr hx),
      c.tests_apply _ hp]
  · rw [indicator_of_notMem (show p ∉ (P.value ∘ Y.E.project) ⁻¹' U from hx),
      indicator_of_notMem (mt hq.mp hx), mul_zero]

theorem transition_respects (c : Transition Y.S V.S) (P : StableParameter Y.E T)
    (Q : StableParameter V.E T) (h : ∀ x, Q.value (c.base x) = P.value x)
    (b : Y.tests.Q →ₗ[ℂ] V.tests.Q)
    (hb : ∀ f, b (Y.tests.classOf f) = V.tests.classOf (c.tests f)) :
    (stableTests Y.s P).Respects (stableTests V.s Q) b := by
  intro U hu x
  obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
  change b (Y.tests.classOf (P.cut (S := Y.S) hu f)) =
    (stableTests V.s Q).project hu (b (Y.tests.classOf f))
  erw [hb (P.cut (S := Y.S) hu f), hb f, transition_cut c P Q h]
  rfl

/-- Agreement of the two parameters on common regular elements. -/
def TargetLevi.Aligned (A : TargetLevi Y V) (P : StableParameter Y.E T)
    (Q : StableParameter V.E T) : Prop :=
  ∀ p : A.W.up.regular, P.value (Y.E.project (A.W.up.ambient p).val) =
    Q.value (V.E.project p.val.val)

variable [CharZero F] (laws : DescentLaws.{u})

theorem TargetLevi.respects (A : TargetLevi Y V) (P : StableParameter Y.E T)
    (Q : StableParameter V.E T) (h : A.Aligned P Q) :
    (stableTests Y.s P).Respects (stableTests V.s Q) (A.restrict laws) := by
  classical
  intro U hu x
  apply StableRestriction.eq_of_eval A.W V.s V.coherent V.central laws.stableSeparation
  intro p
  erw [A.eval laws, (stableTests Y.s P).eval_project, (stableTests V.s Q).eval_project,
    A.eval laws]
  have he : (stableTests Y.s P).index (A.W.up.ambient p) =
      (stableTests V.s Q).index p.val := h p
  simp only [he]

namespace LocalFamily

variable (Z : LocalFamily.{u,w} F)

/-- Pointwise data before descent to the orbital quotients. -/
structure GeometricParameters (T : Type z) [TopologicalSpace T] where
  source : OrbitParameter Z.X.α T
  stable : ∀ i, StableParameter (Z.Y i).E T
  auxiliary : ∀ e r, StableParameter (Z.auxiliary e r).E T
  symmetry : ∀ i, ∀ c ∈ (Z.sym i).members, ∀ x,
    (stable i).value (c.C.base x) = (stable i).value x
  relevant : ∀ e r, (Z.targetLevi e r).Aligned (stable (Z.top e)) (stable (Z.pair e r))
  irrelevant : ∀ e r, (Z.other e r).Aligned (stable (Z.top e)) (auxiliary e r)
  matching : ∀ e (p : (Z.main e).N.rows (Z.upper e).E) (i : Regular Z.X.α),
    i.val ∈ (Z.main e).N.locus (Z.upper e).E p.val →
    source.value i.val = (stable (Z.top e)).value ((Z.upper e).E.project p.val.val)

namespace GeometricParameters
variable {Z} (P : Z.GeometricParameters T)

/-- The full parameter space is sufficient for cutting matching rows. -/
def chart : Z.ClassChart T where
  locus := univ
  closed := isClosed_univ
  source := P.source.value
  continuous := P.source.continuous
  invariant := P.source.invariant
  target e := (P.stable (Z.top e)).value
  continuousTarget e := (P.stable (Z.top e)).continuous
  stable e := (P.stable (Z.top e)).stable
  lands _ _ _ := mem_univ _
  matching e p i hi := ⟨P.matching e p i hi, fun _ => mem_univ _⟩

def cuts : (Z.diagram laws).Cuts T where
  points i := rationalPoints (Z.Y i).J
  auxPoints e r := rationalPoints (Z.auxiliary e r).J
  stable i := stableTests (Z.Y i).s (P.stable i)
  auxiliary e r := stableTests (Z.auxiliary e r).s (P.auxiliary e r)
  symmetry := by
    rintro i g ⟨c, hc, rfl⟩
    exact transition_respects c.C _ _ (P.symmetry i c hc)
      (c.action laws).toLinearMap (c.onTests laws)
  relevant e r := (Z.targetLevi e r).respects laws _ _ (P.relevant e r)
  irrelevant e r := (Z.other e r).respects laws _ _ (P.irrelevant e r)

variable {L : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}

theorem respects (hL : (Z.diagram laws).Transfers (Z.rows laws) L)
    (e : (Z.diagram laws).E) :
    (sourceTests Z.X.d P.source).Respects ((P.cuts laws).stable ((Z.diagram laws).top e))
      ((LinearMap.proj e).comp L) :=
  P.chart.transfer_respects laws hL e

variable [T2Space T] [ZeroDimensionalSpace T] {S : Set T}
    [Fintype (Z.diagram laws).E] [∀ i, Finite ((Z.diagram laws).aut i)]
    [Finite (Z.diagram laws).Equation]

/-- In fixed coordinates, the simultaneous test theorem gives both assertions
on distributions with the specified fiber support. -/
theorem decomposition (hS : S.Finite)
    (h : NonarchimedeanStatement (Z.diagram laws) (Z.rows laws)) :
    ∃ (L : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic)
      (hL : (Z.diagram laws).Transfers (Z.rows laws) L),
      let C := P.cuts laws
      let tr := C.transferGeom (sourceTests Z.X.d P.source) L (P.respects laws hL) hS
      Function.Surjective tr ∧
        (LinearMap.ker tr).map (C.pack S) =
          (Z.diagram laws).relations (fun i => (C.stable i).supported S)
            (fun e r => (C.auxiliary e r).supported S) := by
  obtain ⟨L, hL, _, inj, hi, _⟩ := h
  exact ⟨L, hL, (P.cuts laws).transferGeom_surjective _ L (P.respects laws hL) hS inj,
    (P.cuts laws).transferGeom_kernel _ L (P.respects laws hL) hS (Z.covers laws) hi⟩

end GeometricParameters
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
