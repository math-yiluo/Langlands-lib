import Langlands.Stabilization.Ordinary.Spectral.KernelDetection
import Langlands.Endoscopy.SimultaneousTransfer

/-! Inversion of finite local transfer rows by testing ordinary inducing characters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 160000

open Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe u v p l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} (D : L.CharacterData.{0,l}) (M : S.Levi)

section Interpolation

variable {ι : Type*} (K : ι → LevelKernel (D.measures M))
    (H : KernelAlgebra (fun i => (K i).kernel))

include H in
private theorem isolateLevi (π : L.Rep M) (s : Finset (L.Rep M)) :
    ∃ f : L.Tests M, D.ordinary M π f ≠ 0 ∧ ∀ ρ ∈ s, ρ ≠ π → D.ordinary M ρ f = 0 := by
  have := (D.measures M).lc
  obtain ⟨i,hi⟩ := H.detects (D.measures M).dg π.val
  let C := (K i).compression
  obtain ⟨g,hg⟩ := C.visible_of_full π ((K i).dimension_pos π hi) ((K i).full π)
  obtain ⟨f,hf⟩ := (K i).interpolate (insert π s) (Pi.single π (C.restrict π g))
  have tr (ρ : L.Rep M) : C.matrices.tr ρ f = D.ordinary M ρ f.val :=
    C.ordinary ρ (D.traceable M ρ) f
  refine ⟨f.val, ?_, ?_⟩
  · have he : C.restrict π f = C.restrict π g :=
      (hf π (mem_insert_self _ _)).trans (Pi.single_eq_same _ _)
    have ho : C.matrices.op π f = C.matrices.op π g :=
      congrArg (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis) he
    rw [← tr]
    change Matrix.trace (C.matrices.op π f) ≠ 0
    rw [ho]
    exact hg
  · intro ρ hρ hn
    have he : C.restrict ρ f = 0 :=
      (hf ρ (mem_insert_of_mem hρ)).trans (Pi.single_eq_of_ne hn _)
    have ho : C.matrices.op ρ f = 0 := by
      apply LinearMap.mem_ker.mp
      rw [C.kernel]
      exact LinearMap.mem_ker.mpr he
    rw [← tr]
    change Matrix.trace (C.matrices.op ρ f) = 0
    rw [ho, Matrix.trace_zero]

include H in
theorem interpolateLevi (s : Finset (L.Rep M)) (a : L.Rep M → ℂ) :
    ∃ f : L.Tests M, ∀ ρ ∈ s, D.ordinary M ρ f = a ρ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert π s hn ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg,hg'⟩ := isolateLevi D M K H π s
    refine ⟨f + ((a π - D.ordinary M π f) / D.ordinary M π g) • g, ?_⟩
    intro ρ hρ
    rw [map_add, map_smul, smul_eq_mul]
    rcases mem_insert.mp hρ with rfl | hρ
    · rw [div_mul_cancel₀ _ hg, add_sub_cancel]
    · rw [hg' ρ hρ (by rintro rfl; contradiction), mul_zero, add_zero, hf ρ hρ]

end Interpolation

/-- A finite selection of local data and stable characters detecting one
ordinary representation on the inducing Levi. -/
structure LocalInversion (π : L.Rep M) where
  J : Type p
  [finite : Fintype J]
  source : Tests.{u,v}
  test : L.Tests M →ₗ[ℂ] source.Test
  target : J → Tests.{u,v}
  matching : ∀ j, Matching source (target j)
  stable : ∀ j, (target j).Q →ₗ[ℂ] ℂ
  delta : J → L.Rep M →₀ ℂ
  ordinary : ∀ j f, ∃ g : (target j).Test,
    (∀ x : (matching j).regular, (target j).orbital x.val g = (matching j).row x (test f)) ∧
    stable j ((target j).classOf g) =
      ∑ ρ ∈ (delta j).support, delta j ρ * D.ordinary M ρ f
  detects : ∀ f, (∀ j, ∃ g : (target j).Test,
    (∀ x : (matching j).regular, (target j).orbital x.val g = (matching j).row x (test f)) ∧
    stable j ((target j).classOf g) = 0) → D.ordinary M π f = 0

attribute [instance] LocalInversion.finite

namespace LocalInversion

variable {D M} {π : L.Rep M} (P : LocalInversion D M π)

def rows (a : L.Rep M → ℂ) (j : P.J) : ℂ :=
  ∑ ρ ∈ (P.delta j).support, P.delta j ρ * a ρ

def evaluate : L.Tests M →ₗ[ℂ] (P.J → ℂ) :=
  LinearMap.pi fun j => ∑ ρ ∈ (P.delta j).support, P.delta j ρ • D.ordinary M ρ

theorem evaluate_apply (f : L.Tests M) (j : P.J) :
    P.evaluate f j = P.rows (fun ρ => D.ordinary M ρ f) j := by
  simp only [evaluate, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, rows]

theorem kernel : P.evaluate.ker ≤ (D.ordinary M π).ker := by
  intro f hf
  apply LinearMap.mem_ker.mpr
  apply P.detects f
  intro j
  obtain ⟨g,hm,hg⟩ := P.ordinary j f
  exact ⟨g,hm,hg.trans ((P.evaluate_apply f j).symm.trans
    (congrFun (LinearMap.mem_ker.mp hf) j))⟩

theorem exists_inverse :
    ∃ r : (P.J → ℂ) →ₗ[ℂ] ℂ, ∀ f, r (P.evaluate f) = D.ordinary M π f := by
  obtain ⟨s,hs⟩ := P.evaluate.rangeRestrict.exists_rightInverse_of_surjective
    P.evaluate.range_rangeRestrict
  obtain ⟨r,hr⟩ := ((D.ordinary M π).comp s).exists_extend
  refine ⟨r, fun f => ?_⟩
  have he : P.evaluate (s (P.evaluate.rangeRestrict f)) = P.evaluate f :=
    congrArg Subtype.val (DFunLike.congr_fun hs (P.evaluate.rangeRestrict f))
  refine (DFunLike.congr_fun hr (P.evaluate.rangeRestrict f)).trans ?_
  change D.ordinary M π (s (P.evaluate.rangeRestrict f)) = _
  rw [← sub_eq_zero, ← map_sub]
  exact LinearMap.mem_ker.mp (P.kernel (LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])))

/-- Extension of the ordinary coordinate to all row values. -/
def inverse : (P.J → ℂ) →ₗ[ℂ] ℂ := P.exists_inverse.choose

theorem inverse_evaluate (f : L.Tests M) : P.inverse (P.evaluate f) = D.ordinary M π f :=
  P.exists_inverse.choose_spec f

variable {ι : Type*} (K : ι → LevelKernel (D.measures M))
    (H : KernelAlgebra (fun i => (K i).kernel))

include H in
theorem recover (a : L.Rep M → ℂ) : P.inverse (P.rows a) = a π := by
  let s := univ.biUnion fun j => (P.delta j).support
  obtain ⟨f,hf⟩ := interpolateLevi D M K H (insert π s) a
  have he : P.evaluate f = P.rows a := by
    funext j
    rw [P.evaluate_apply]
    refine sum_congr rfl fun ρ hρ => congrArg (P.delta j ρ * ·) (hf ρ ?_)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hρ⟩)
  rw [← he, P.inverse_evaluate, hf π (mem_insert_self _ _)]

include H in
theorem factors (ρ : L.Rep M) :
    P.inverse (fun j => P.delta j ρ) = if π = ρ then 1 else 0 := by
  have he : P.rows (fun τ => if τ = ρ then 1 else 0) = fun j => P.delta j ρ := by
    funext j
    by_cases hr : ρ ∈ (P.delta j).support
    · simp [rows, mul_ite, hr]
    · simp [rows, mul_ite, hr, Finsupp.notMem_support_iff.mp hr]
  rw [← he, P.recover K H]

end LocalInversion

end Langlands.Stabilization.Ordinary.Spectral
