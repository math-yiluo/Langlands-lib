import Langlands.Representation.Character.FiniteFamilyProof
import Langlands.Stabilization.Local.Weighted.Stable
import Langlands.Stabilization.Local.Weighted.FullLeviComparison
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite inversion of local spectral transfer on a block of smooth admissible characters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 240000

open Finset Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.HarmonicAnalysis
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe p q

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : SourceSpace F) (n : ℕ)

/-- A finite block of ordinary irreducible admissible characters of the inducing group. -/
structure PadicCharacters where
  untwisted : M.α = CategoryTheory.Iso.refl _
  trivial : M.D.ω = 1
  π : Fin n → SmoothRep.{0,0,p} ℂ (rationalPoints M.G)
  admissible : ∀ a, (π a).IsAdmissible
  irreducible : ∀ a, (π a).IsIrreducible
  distinct : Pairwise (fun a b => ¬ Nonempty ((π a).representation.Equiv (π b).representation))

namespace PadicCharacters

variable {M n} (P : PadicCharacters.{p} M n)

def trace (a : Fin n) : Distribution (rationalPoints M.G) :=
  Langlands.Character.distribution M.D.dg (P.π a).representation (P.admissible a)

theorem independent : LinearIndependent ℂ P.trace :=
  Langlands.Character.finiteFamilyLinearIndependence _ M.D.dg n P.π
    P.admissible P.irreducible P.distinct

/-- Interpolate arbitrary trace values by a single compact test. -/
theorem interpolate (v : Fin n → ℂ) : ∃ f, ∀ a, P.trace a f = v a := by
  let B := Fintype.linearCombination ℂ P.trace
  have hi : Function.Injective B :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp P.independent
  have hs := LinearMap.flip_surjective_iff₁.mpr hi
  obtain ⟨f,hf⟩ := hs (Fintype.linearCombination ℂ v)
  refine ⟨f,fun a => ?_⟩
  have he := DFunLike.congr_fun hf (Pi.single a 1)
  change B (Pi.single a 1) f = _ at he
  simpa only [B, Fintype.linearCombination_apply_single, one_smul] using he

variable [CharZero F]

/-- Each inducing row is a stable form evaluated on an actual matched test.
The support restriction is a condition on the common kernel of the block. -/
structure Rows (J : Type q) where
  datum : J → LocalWeightedDatum M (WeilAt F)
  stable : ∀ t, (datum t).Y.tests.Q →ₗ[ℂ] ℂ
  supported : ∀ t f, (∀ a, P.trace a f = 0) →
    stable t ((datum t).transfer (M.tests.classOf f)) = 0

namespace Rows

variable {P} {J : Type q} (A : P.Rows J)

def row (t : J) : Distribution (rationalPoints M.G) :=
  ((A.stable t).comp (A.datum t).transfer).comp M.tests.classOf

theorem coefficients (t : J) : ∃ c : Fin n → ℂ, ∑ a, c a • P.trace a = A.row t := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  apply mem_span_of_iInf_ker_le_ker
  intro f hf
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf
  exact A.supported t f hf

def delta (t : J) : Fin n → ℂ := (A.coefficients t).choose

def transform (t : J) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ a, A.delta t a • LinearMap.proj a

theorem apply_transform (t : J) (v : Fin n → ℂ) :
    A.transform t v = ∑ a, A.delta t a * v a := by
  simp only [transform, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

theorem match_test (t : J) (f : SchwartzBruhat (rationalPoints M.G)) :
    A.transform t (fun a => P.trace a f) = A.row t f := by
  rw [apply_transform]
  simpa only [delta, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
    DFunLike.congr_fun (A.coefficients t).choose_spec f

theorem unique (t : J) (c : Fin n → ℂ)
    (hc : ∀ f, ∑ a, c a * P.trace a f = A.row t f) : c = A.delta t := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mp P.independent
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    show ∑ a, A.delta t a • P.trace a = A.row t from (A.coefficients t).choose_spec]
  exact LinearMap.ext fun f => by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hc f

/-- A finite combination on the local data recovering one ordinary character. -/
def Inverts (a : Fin n) (c : J →₀ ℂ) : Prop :=
  ∀ f, ∑ t ∈ c.support, c t * A.row t f = P.trace a f

theorem recover {a : Fin n} {c : J →₀ ℂ} (hc : A.Inverts a c) (v : Fin n → ℂ) :
    ∑ t ∈ c.support, c t * A.transform t v = v a := by
  obtain ⟨f,hf⟩ := P.interpolate v
  rw [← funext hf]
  simp only [A.match_test, hc f]

/-- A joint-kernel test for one character suffices, even for an infinite family of rows. -/
theorem exists_inverse (a : Fin n)
    (detect : ∀ f, (∀ t, A.row t f = 0) → P.trace a f = 0) :
    ∃ c, A.Inverts a c := by
  have hp : (LinearMap.proj a : (Fin n → ℂ) →ₗ[ℂ] ℂ) ∈ Submodule.span ℂ (Set.range A.transform) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    obtain ⟨f,hf⟩ := P.interpolate v
    change v a = 0
    rw [← hf a]
    apply detect f
    intro t
    rw [← A.match_test, funext hf]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
    exact hv t
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨c,fun f => ?_⟩
  simpa only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.proj_apply, A.match_test] using DFunLike.congr_fun hc (fun b => P.trace b f)

end Rows
end PadicCharacters
end Langlands.Stabilization.Ordinary.Spectral
