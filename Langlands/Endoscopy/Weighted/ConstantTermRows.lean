import Langlands.Endoscopy.Weighted.ClassMotion
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.Endoscopy.Weighted.UnitSpecialization

/-! # Constant term rows and localization of induced distributions -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted.Unramified
open OrbitalGerm OrbitalTranslation
universe u v w s e t l r

variable {A B : Tests.{u,v}} {C : Type w} [TopologicalSpace C]
  {Y : Type s} [TopologicalSpace Y]

/-- Rows of a normalized constant term from the ambient tests `B` to the
Levi tests `A` on a dense set of ambient-regular Levi indices. -/
structure ConstantTermRows [TopologicalSpace A.Index] (p : A.Index → C) (q : B.Index → Y) where
  constant : B.Test →ₗ[ℂ] A.Test
  rows : Matching B A
  regular : Dense rows.regular
  eval : ∀ f : A.Q, Continuous fun i => A.eval i f
  label : Continuous p
  classes : C → Y
  cont : Continuous classes
  support : MatchedInvariants rows q p classes
  formula : ∀ f j, A.orbital j.val (constant f) = rows.row j f

namespace ConstantTermRows
variable [TopologicalSpace A.Index] {p : A.Index → C} {q : B.Index → Y}
  (N : ConstantTermRows p q)

/-- The raw test map descends by continuity on the dense set of comparison. -/
def onTests : B.Q →ₗ[ℂ] A.Q := B.kernel.liftQ (A.classOf.comp N.constant) (by
  intro f hf
  change A.classOf (N.constant f) = 0
  rw [← LinearMap.mem_ker, A.ker_classOf, Tests.kernel, Submodule.mem_iInf]
  have hz : (fun i => A.eval i (A.classOf (N.constant f))) = fun _ => 0 := by
    apply Continuous.ext_on N.regular (N.eval _) continuous_const
    intro i hi
    exact (N.formula f ⟨i, hi⟩).trans (N.rows.kernel_le_ker_row ⟨i, hi⟩ hf)
  exact fun i => congrFun hz i)

theorem transfer : N.rows.IsTransfer N.onTests := N.formula

/-- Induction in the given Haar frames. -/
def induce : Dist A →ₗ[ℂ] Dist B := N.onTests.dualMap

theorem apply_class (γ : Dist A) (f : B.Test) :
    N.induce γ (B.classOf f) = γ (A.classOf (N.constant f)) := rfl

theorem localize (x : C) {γ : Dist A} (hγ : γ ∈ geometricAt A (classFilter p x)) :
    N.induce γ ∈ geometricAt B (classFilter q (N.classes x)) := by
  rw [geometricAt, Submodule.mem_dualAnnihilator] at hγ ⊢
  intro f hf
  exact hγ (N.onTests f) ((rowsNear_of_invariants N.support N.cont x).transfer_vanishing
    N.transfer (detects_of_invariants denseDetection N.rows N.label N.eval N.regular x) hf)

include N in
theorem eq_dense {S : Set A.Index} (dense : Dense S) {f g : A.Test}
    (eqn : ∀ i, i ∈ S → A.orbital i f = A.orbital i g) : A.classOf f = A.classOf g := by
  apply (A.classOf_eq_iff _ _).mpr
  exact congrFun (Continuous.ext_on dense (N.eval (A.classOf f)) (N.eval (A.classOf g)) eqn)

/-- Constant terms in stages need only agree on a dense set of indices. -/
theorem transitive {D : Tests.{u,v}} {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace B.Index] {r : D.Index → Z}
    (U : ConstantTermRows q r) (V : ConstantTermRows p r)
    {S : Set A.Index} (dense : Dense S)
    (eqn : ∀ f i, i ∈ S → A.orbital i (N.constant (U.constant f)) = A.orbital i (V.constant f)) :
    U.induce.comp N.induce = V.induce := by
  have h : N.onTests.comp U.onTests = V.onTests := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := D.kernel.mkQ_surjective x
    change A.classOf (N.constant (U.constant f)) = A.classOf (V.constant f)
    exact N.eq_dense dense (eqn f)
  exact congrArg LinearMap.dualMap h

/-- Translation compatibility after passage to invariant tests. -/
theorem commute (a : OrbitalTranslation A) (b : OrbitalTranslation B)
    {S : Set A.Index} (dense : Dense S)
    (eqn : ∀ f i, i ∈ S → A.orbital i (a.test (N.constant f)) =
      A.orbital i (N.constant (b.test f))) (γ : Dist A) :
    N.induce (a.onDist γ) = b.onDist (N.induce γ) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := B.kernel.mkQ_surjective x
  apply congrArg γ
  change A.classOf (a.test (N.constant f)) = A.classOf (N.constant (b.test f))
  exact N.eq_dense dense (eqn f)

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {P : TwistedSpace G X}

/-- A compactly supported locally constant test is fixed by all sufficiently
small left translations, uniformly on the entire twisted space. -/
theorem eventually_left_eq (hP : P.IsTopological) {f : X → ℂ}
    (hf : IsLocallyConstant f) (hk : HasCompactSupport f) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ y, f (P.left g y) = f y := by
  have h : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ tsupport f, f (P.left g y) = f y := by
    refine hk.isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
    have hy : ∀ᶠ w in 𝓝 y, f w = f y := (hf.isOpen_fiber (f y)).mem_nhds rfl
    have ha := hP.continuous_left.tendsto' ((1 : G), y) y (P.one_left y)
    filter_upwards [ha.eventually hy, (continuous_snd.tendsto ((1 : G), y)).eventually hy]
      with z hz hz'
    exact hz.trans hz'.symm
  have hi : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : G)
  filter_upwards [h, hi.eventually h] with g hg hg'
  intro y
  by_cases hy : y ∈ tsupport f
  · exact hg y hy
  by_cases hgy : P.left g y ∈ tsupport f
  · have he := hg' (P.left g y) hgy
    rw [← P.mul_left, inv_mul_cancel, P.one_left] at he
    exact he.symm
  · rw [image_eq_zero_of_notMem_tsupport hgy, image_eq_zero_of_notMem_tsupport hy]

variable {R : Type r} [TopologicalSpace R]

/-- Testwise constancy of the translated distribution after induction. -/
theorem locally_constant (hP : P.IsTopological) (z : R → G) (hz : Continuous z)
    (a : R → OrbitalTranslation A) (chart : OrbitalTranslation.Chart A X)
    (tests : ∀ f, IsLocallyConstant (chart.fn f) ∧ HasCompactSupport (chart.fn f))
    (pull : ∀ b f, chart.fn ((a b).test f) = chart.fn f ∘ P.left (z b))
    (γ : Dist A) (x : R) (f : B.Q) :
    ∀ᶠ b in 𝓝 x, N.induce ((a b).onDist γ) f = N.induce ((a x).onDist γ) f := by
  obtain ⟨g, hg⟩ := A.kernel.mkQ_surjective (N.onTests f)
  change ∀ᶠ b in 𝓝 x, γ ((a b).onTests (N.onTests f)) = γ ((a x).onTests (N.onTests f))
  rw [← hg]
  have ht : Tendsto (fun b => z b * (z x)⁻¹) (𝓝 x) (𝓝 1) :=
    (hz.mul continuous_const).tendsto' x _ (mul_inv_cancel (z x))
  filter_upwards [ht.eventually (eventually_left_eq hP (tests g).1 (tests g).2)] with b hb
  change γ (A.classOf ((a b).test g)) = γ (A.classOf ((a x).test g))
  apply congrArg (fun t => γ (A.classOf t))
  apply chart.inj
  rw [pull, pull]
  funext y
  simpa only [Function.comp_apply, ← P.mul_left, inv_mul_cancel_right] using hb (P.left (z x) y)

/-- A translated distribution, induced to the larger Levi, admits local
slices at each parameter where the orbital data are available. -/
theorem sliced [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (hP : P.IsTopological) (z : R → G) (hz : Continuous z)
    (a : R → OrbitalTranslation A) (chart : OrbitalTranslation.Chart A X)
    (tests : ∀ f, IsLocallyConstant (chart.fn f) ∧ HasCompactSupport (chart.fn f))
    (pull : ∀ b f, chart.fn ((a b).test f) = chart.fn f ∘ P.left (z b))
    (σ : R → C → C) (hc : Continuous fun u : R × C => σ u.1 u.2)
    (move : ∀ b i, p ((a b).index i) = σ b (p i))
    {γ : Dist A} (c : C) (hγ : γ ∈ geometricAt A (classFilter p c))
    {J : Ordinary B} {O : OrbitalSpace B q} (D : LeviSlices.{u,v,s,e} J O)
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (x : R) (hx : D.OrbitData.{u,v,s,e,t,l} F (N.classes (σ x c))) :
    SlicedFamily.{u,v,r,s,e} J (fun b => N.induce ((a b).onDist γ)) x := by
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, q, O, D,
    fun b => N.classes (σ b c), D.atClass_of_orbitData F _ hx,
    (N.cont.comp (hc.comp (continuous_id.prodMk continuous_const))).continuousAt, ?_,
    N.locally_constant hP z hz a chart tests pull γ x⟩
  exact Eventually.of_forall fun b => N.localize _ ((a b).onDist_local
    (hc.comp (continuous_const.prodMk continuous_id)) (move b) c hγ)

end ConstantTermRows
end Langlands.Endoscopy.Weighted.Unramified
