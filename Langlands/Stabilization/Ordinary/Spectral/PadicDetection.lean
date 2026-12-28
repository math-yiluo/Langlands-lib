import Langlands.Stabilization.Ordinary.Spectral.PadicInversion
import Langlands.Endoscopy.SimultaneousTransfer.BranchTransfer

/-! Detecting finite spectral blocks on the image of simultaneous transfer. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 240000

open Finset Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.Weighted Langlands.HarmonicAnalysis
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral.PadicCharacters

universe p w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {n : ℕ}
    (P : PadicCharacters.{p} M n) {I : Type w} (D : I → LocalWeightedDatum M (WeilAt F))

/-- Transfer of compact source tests followed by the stable orbital quotient. -/
def send (i : I) : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] (D i).Y.tests.Q :=
  (D i).transfer.comp M.tests.classOf

/-- The part of a stable coordinate coming from the common trace kernel. -/
def invisible (i : I) : Submodule ℂ (D i).Y.tests.Q :=
  (LinearMap.ker (LinearMap.pi P.trace)).map (send D i)

abbrev Reduced (i : I) := (D i).Y.tests.Q ⧸ P.invisible D i

def reduce : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] (∀ i, P.Reduced D i) :=
  LinearMap.pi fun i => (P.invisible D i).mkQ.comp (send D i)

theorem reduce_zero (f : SchwartzBruhat (rationalPoints M.G)) :
    P.reduce D f = 0 ↔ ∀ i, ∃ g, (∀ a, P.trace a g = 0) ∧ send D i g = send D i f := by
  constructor
  · intro h i
    obtain ⟨g,hg,he⟩ := (Submodule.Quotient.mk_eq_zero (P.invisible D i)).mp
      (show (P.invisible D i).mkQ (send D i f) = 0 from congrFun h i)
    exact ⟨g,fun a => congrFun (LinearMap.mem_ker.mp hg) a,he⟩
  · intro h
    funext i
    obtain ⟨g,hg,he⟩ := h i
    exact (Submodule.Quotient.mk_eq_zero (P.invisible D i)).mpr
      ⟨g,LinearMap.mem_ker.mpr (funext hg),he⟩

/-- A single functional on the product of the reduced stable quotients suffices. -/
theorem dual_of_kernel (a : Fin n) (hk : LinearMap.ker (P.reduce D) ≤ LinearMap.ker (P.trace a)) :
    ∃ r : Module.Dual ℂ (∀ i, P.Reduced D i), ∀ f, r (P.reduce D f) = P.trace a f := by
  have hm : P.trace a ∈ LinearMap.range (P.reduce D).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hf => LinearMap.mem_ker.mp (hk hf)
  obtain ⟨r,hr⟩ := hm
  exact ⟨r,fun f => DFunLike.congr_fun hr f⟩

/-- Pull back one stable functional for each datum along the quotient maps. -/
def dualRows (r : Module.Dual ℂ (∀ i, P.Reduced D i)) : P.Rows I where
  datum := D
  stable i := (r.comp (LinearMap.single ℂ (P.Reduced D) i)).comp (P.invisible D i).mkQ
  supported := by
    intro i f hf
    have hz := (P.reduce_zero D f).mpr fun _ => ⟨f,hf,rfl⟩
    change r (Pi.single i (P.reduce D f i)) = 0
    rw [hz, Pi.zero_apply, Pi.single_zero, map_zero]

/-- Exactly when can the desired distribution be written as the sum of stable
pullbacks supported on the prescribed block? -/
theorem supported_iff [Fintype I] (a : Fin n) :
    LinearMap.ker (P.reduce D) ≤ LinearMap.ker (P.trace a) ↔
      ∃ A : P.Rows I, A.datum = D ∧ ∀ f, ∑ i, A.row i f = P.trace a f := by
  constructor
  · intro hk
    obtain ⟨r,hr⟩ := P.dual_of_kernel D a hk
    refine ⟨P.dualRows D r,rfl,fun f => ?_⟩
    change ∑ i, r (Pi.single i (P.reduce D f i)) = _
    rw [← map_sum, LinearMap.sum_single_apply, hr]
  · rintro ⟨A,rfl,hA⟩ f hf
    have hg := (P.reduce_zero A.datum f).mp (LinearMap.mem_ker.mp hf)
    rw [LinearMap.mem_ker, ← hA]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨g,hg,he⟩ := hg i
    exact (congrArg (A.stable i) he.symm).trans (A.supported i g hg)

theorem rows_of_kernel [Finite I] (a : Fin n)
    (hk : LinearMap.ker (P.reduce D) ≤ LinearMap.ker (P.trace a)) :
    ∃ A : P.Rows I, A.datum = D ∧ ∃ c, A.Inverts a c := by
  let := Fintype.ofFinite I
  obtain ⟨A,hA,hs⟩ := (P.supported_iff D a).mp hk
  refine ⟨A,hA,A.exists_inverse a ?_⟩
  intro f hf
  rw [← hs]
  exact sum_eq_zero fun i _ => hf i

/-- A cut on ordinary orbital classes can be used if it preserves each
transfer kernel, kills the common trace kernel and retains the selected trace. -/
theorem kernel_of_cut (a : Fin n)
    (injective : ∀ x : M.tests.Q, (∀ i, (D i).transfer x = 0) → x = 0)
    (Q : Module.End ℂ M.tests.Q)
    (stable : ∀ i, LinearMap.ker (D i).transfer ≤ LinearMap.ker ((D i).transfer.comp Q))
    (kills : ∀ f, (∀ b, P.trace b f = 0) → Q (M.tests.classOf f) = 0)
    (keeps : ∀ f, Q (M.tests.classOf f) = 0 → P.trace a f = 0) :
    LinearMap.ker (P.reduce D) ≤ LinearMap.ker (P.trace a) := by
  intro f hf
  apply LinearMap.mem_ker.mpr
  apply keeps f
  apply injective
  intro i
  obtain ⟨g,hg,he⟩ := (P.reduce_zero D f).mp (LinearMap.mem_ker.mp hf) i
  have hfg : M.tests.classOf f - M.tests.classOf g ∈ LinearMap.ker (D i).transfer := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact he.symm
  have h := LinearMap.mem_ker.mp (stable i hfg)
  rwa [LinearMap.comp_apply, map_sub, kills g hg, sub_zero] at h

section Family

variable {Z : LocalFamily.{0,w} F} (C : Z.BranchTransfer.{0,w,z})
    (dual : Z.Ell → TwistedMatrixLGroup (WeilAt F))
    (cocycle : ∀ i, WeilAt F → ComplexGL (dual i).n)
    (datum : ∀ i, EndoscopicDatum (dual i) (cocycle i))

/-- Install the measured rows of a local family at the given matrix data. -/
def branchDatum (i : Z.Ell) : LocalWeightedDatum Z.X (WeilAt F) where
  dual := dual i
  cocycle := cocycle i
  datum := datum i
  Y := Z.Y (Z.top i)
  pair := Z.main i
  transfer := (Z.main i).transfer normDensity.laws.toDescentLaws (C.ambient.data.top i)
  matchesTests := (Z.main i).isTransfer normDensity.laws.toDescentLaws (C.ambient.data.top i)

theorem branch_injective (x : Z.X.tests.Q)
    (hx : ∀ i, (branchDatum C dual cocycle datum i).transfer x = 0) : x = 0 := by
  apply C.image.1
  exact (show C.transfer x = 0 from funext hx).trans (map_zero C.transfer).symm

theorem branch_rows (P : PadicCharacters.{p} Z.X n) (a : Fin n)
    (Q : Module.End ℂ Z.X.tests.Q)
    (stable : ∀ i, LinearMap.ker (branchDatum C dual cocycle datum i).transfer ≤
      LinearMap.ker ((branchDatum C dual cocycle datum i).transfer.comp Q))
    (kills : ∀ f, (∀ b, P.trace b f = 0) → Q (Z.X.tests.classOf f) = 0)
    (keeps : ∀ f, Q (Z.X.tests.classOf f) = 0 → P.trace a f = 0) :
    ∃ A : P.Rows Z.Ell, A.datum = branchDatum C dual cocycle datum ∧
      (∀ i, (A.datum i).pair.rows.Determines) ∧ ∃ c, A.Inverts a c := by
  obtain ⟨A,he,hc⟩ := P.rows_of_kernel _ a (P.kernel_of_cut _ a
    (branch_injective C dual cocycle datum) Q stable kills keeps)
  exact ⟨A,he,fun i => (A.datum i).pair.determines normDensity.laws.toDescentLaws,hc⟩

end Family
end Langlands.Stabilization.Ordinary.Spectral.PadicCharacters
