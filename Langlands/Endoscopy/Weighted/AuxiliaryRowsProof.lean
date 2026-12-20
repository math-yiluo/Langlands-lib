import Langlands.Endoscopy.Weighted.AuxiliaryRows
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.Endoscopy.Weighted.CentralSupportProof

/-! # Transport and central shifts for a single auxiliary matching -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted

universe u v t s

section General

variable {A : Tests.{u,v}} {Y : Type*} [TopologicalSpace Y]

/-- Each local dual lies in the sum of all local duals. -/
theorem geometricAt_le_geometric {X : Type*} (L : X → Filter A.Index) (c : X) :
    geometricAt A (L c) ≤ geometric A L :=
  le_iSup (fun c => geometricAt A (L c)) c

/-- An evaluation lies in the local dual at its own class. -/
theorem eval_mem_geometricAt (p : A.Index → Y) (j : A.Index) :
    A.eval j ∈ geometricAt A (classFilter p (p j)) := by
  rw [geometricAt, Submodule.mem_dualAnnihilator]
  intro f hf
  obtain ⟨U, hU, hsub⟩ := mem_comap.mp hf
  exact hsub (show p j ∈ U from mem_of_mem_nhds hU)

theorem eval_mem_geometric (p : A.Index → Y) (j : A.Index) :
    A.eval j ∈ geometric A (classFilter p) :=
  geometricAt_le_geometric (classFilter p) (p j) (eval_mem_geometricAt p j)

namespace OrbitalTranslation

/-- Translation preserves the sum of the local duals when it moves classes by a
continuous map. -/
theorem onDist_mem_geometric (a : OrbitalTranslation A) {p : A.Index → Y} {σ : Y → Y}
    (hs : Continuous σ) (hp : ∀ i, p (a.index i) = σ (p i)) {δ : Dist A}
    (hδ : δ ∈ geometric A (classFilter p)) : a.onDist δ ∈ geometric A (classFilter p) := by
  have h : (geometric A (classFilter p)).map a.onDist ≤ geometric A (classFilter p) := by
    rw [geometric, Submodule.map_iSup]
    refine iSup_le fun c => ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact geometricAt_le_geometric (classFilter p) (σ c) (a.onDist_local hs hp c hτ)
  exact h ⟨δ, hδ, rfl⟩

/-- The transpose of a translation on an evaluation. -/
theorem onDist_eval (a : OrbitalTranslation A) (i : A.Index) :
    a.onDist (A.eval i) = (a.factor i : ℂ) • A.eval (a.index i) :=
  LinearMap.ext fun f => a.eval_onTests i f

/-- Raw translations that commute have commuting transposes on distributions. -/
theorem onDist_comm {a b : OrbitalTranslation A} (h : Function.Commute a.test b.test)
    (δ : Dist A) : a.onDist (b.onDist δ) = b.onDist (a.onDist δ) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  change δ (A.classOf (b.test (a.test f))) = δ (A.classOf (a.test (b.test f)))
  rw [h f]

end OrbitalTranslation

end General

end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s

variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] [TopologicalSpace B.Index]
  {D : Auxiliary B} {q : B.Index → C} {V : Set B.Index}

namespace AuxiliaryRows

variable (R : AuxiliaryRows D q V) (hq : Continuous q) (hV : Dense V)
  (he : ∀ f : B.Q, Continuous fun j => B.eval j f)
include hq hV he

/-- The transpose of the test transfer takes the local dual at `c` to the local
dual at `d c`: a test vanishing near `d c` transfers to one vanishing near `c`. -/
theorem dualMap_mem_geometricAt (c : C) {δ : Dist B}
    (hδ : δ ∈ geometricAt B (classFilter q c)) :
    R.T.dualMap δ ∈ geometricAt D.aux (classFilter R.p (R.d c)) := by
  have hdet : Detects B (classFilter q c) R.m.regular :=
    detects_of_invariants denseDetection R.m hq he (hV.mono R.sub) c
  have hnear := rowsNear_of_invariants R.matched R.continuous c
  rw [geometricAt, Submodule.mem_dualAnnihilator] at hδ ⊢
  intro f hf
  exact hδ _ (hnear.transfer_vanishing R.transfer hdet hf)

theorem dualMap_mem_geometric {δ : Dist B} (hδ : δ ∈ geometric B (classFilter q)) :
    R.T.dualMap δ ∈ geometric D.aux (classFilter R.p) := by
  have h : (geometric B (classFilter q)).map R.T.dualMap ≤ geometric D.aux (classFilter R.p) := by
    rw [geometric, Submodule.map_iSup]
    refine iSup_le fun c => ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact geometricAt_le_geometric (classFilter R.p) (R.d c)
      (R.dualMap_mem_geometricAt hq hV he c hτ)
  exact h ⟨δ, hδ, rfl⟩

/-- On geometric distributions the translated lift is `z_x^* T^*`. -/
theorem atCenter_eq (x : D.C) {δ : Dist B} (hδ : δ ∈ geometric B (classFilter q)) :
    D.atCenter x δ = (R.z x).onDist (R.T.dualMap δ) := by
  change D.translate x (D.lift δ) = _
  rw [R.lift δ hδ, R.translate x _ (R.dualMap_mem_geometric hq hV he hδ)]

theorem atCenter_mem_geometric (x : D.C) {δ : Dist B}
    (hδ : δ ∈ geometric B (classFilter q)) :
    D.atCenter x δ ∈ geometric D.aux (classFilter R.p) := by
  rw [R.atCenter_eq hq hV he x hδ]
  exact (R.z x).onDist_mem_geometric (R.cont x) (R.classes x)
    (R.dualMap_mem_geometric hq hV he hδ)

/-- The local lift at every class, with class map `s_x ∘ d` and representative
`T (z_x f)` of a test `f`. -/
theorem localLift (x : D.C) (c : C) : D.LocalLift q V c x R.p (R.action x ∘ R.d) := by
  refine ⟨((R.cont x).comp R.continuous).continuousAt, Eventually.of_forall fun j hj => ?_,
    fun f => ⟨R.T ((R.z x).onTests f), fun τ hτ => ?_, Eventually.of_forall fun j _ => ?_⟩⟩
  · have hreg : j ∈ R.m.regular := R.sub hj
    rw [R.atCenter_eq hq hV he x (eval_mem_geometric q j),
      dualMap_eval R.transfer ⟨j, hreg⟩, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_smul, OrbitalTranslation.onDist_eval]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
    rw [Set.mem_preimage, Set.mem_singleton_iff, R.classes, R.matched ⟨j, hreg⟩ i hi]
    rfl
  · rw [R.atCenter_eq hq hV he x (geometricAt_le_geometric (classFilter q) c hτ)]
    rfl
  · rw [R.atCenter_eq hq hV he x (eval_mem_geometric q j)]
    rfl

end AuxiliaryRows

/-- Support of the lift, the translated lift on geometric distributions, and the
local lift at every class. -/
theorem auxiliaryTransport : AuxiliaryTransportStatement.{u,v,s} := by
  intro B C _ _ D q V R hq hV he
  refine ⟨fun c => ?_, fun x => ⟨fun δ hδ => R.atCenter_eq hq hV he x hδ, ?_,
    fun c => R.localLift hq hV he x c⟩⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    rw [R.lift δ (geometricAt_le_geometric (classFilter q) c hδ)]
    exact R.dualMap_mem_geometricAt hq hV he c hδ
  · rintro _ ⟨δ, hδ, rfl⟩
    exact R.atCenter_mem_geometric hq hV he x hδ

/-- The central-shift conclusions, given one common finite resolution for a
geometric distribution and its small translates. -/
theorem auxiliaryShift_of (hS : ShiftedCellsStatement.{u,v,s,t}) :
    AuxiliaryShiftStatement.{u,v,t,s} := by
  intro F _ _ _ _ J _ S B C _ _ _ D q V R b σ M hq hV he hσ hb hlim δ hδ
  have hx : ∀ x, D.atCenter x δ ∈ M.W.space ∧
      ∀ᶠ t in 𝓝 1, D.atCenter x ((b t).onDist δ) = (M.a t).onDist (D.atCenter x δ) := by
    intro x
    refine ⟨M.covers _ ((R.O.finiteOrbitSupport _).mp
      (R.atCenter_mem_geometric hq hV he x hδ)), ?_⟩
    filter_upwards [M.rows, M.commute x] with t ht hc
    have hbδ : (b t).onDist δ ∈ geometric B (classFilter q) :=
      (b t).onDist_mem_geometric (hσ t) (hb t) hδ
    rw [R.atCenter_eq hq hV he x hbδ, R.atCenter_eq hq hV he x hδ,
      ht.dualMap (hV.mono R.sub) he R.transfer δ]
    exact OrbitalTranslation.onDist_comm hc _
  obtain ⟨P, hP, hres, hres'⟩ := hS B C D q R.height (Torus F J) (𝓝 1) b σ hσ hb hlim δ hδ
  exact ⟨hx, P, M.W, fun t => (M.a t).onDist, hP, hres, hres', M.ordinary, fun x _ => hx x⟩

/-- The transport and central-shift conclusions, given one common finite
resolution for a geometric distribution and its small translates. -/
theorem auxiliaryRows_of (hS : ShiftedCellsStatement.{u,v,s,t}) :
    AuxiliaryRowsStatement.{u,v,t,s} :=
  ⟨auxiliaryTransport, auxiliaryShift_of hS⟩

/-- MW II.4.5–8 for a single auxiliary matching: transport of the lift and the
central-shift expansion of the auxiliary form. -/
theorem auxiliaryRows : AuxiliaryRowsStatement.{u,v,t,s} :=
  auxiliaryRows_of shiftedCells

end Langlands.Endoscopy.Weighted.Unramified
