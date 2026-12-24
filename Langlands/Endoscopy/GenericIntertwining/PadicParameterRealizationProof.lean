import Langlands.Endoscopy.GenericIntertwining.PadicParameterRealization
import Langlands.Endoscopy.GenericIntertwining.PadicScalarDataProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameterProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocksProof

/-! # From nonzero signed occurrences to the split central character -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalMatrix CentralBlocks LiftScalar MatrixWeight OppositeRoot
open Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open scoped Classical

universe u v a b l g d

namespace GLBlocks

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {V : Type d} [AddCommGroup V] [Module ℂ V]

section

variable {T : Type g} [Group T] {F : PadicField.{u} p} {c : FullMap.{u,v,a} F}
  {π : Representation ℂ T V} {m : T} {τ : Lattice n →+ Additive ℂˣ} {y : Lattice n}

/-- Conjugate the GL embedding at the same time as translating the occurrence. -/
theorem translate (hm : m ∈ Subgroup.center T) (g : T) {z : V}
    (hz : z ∈ generators F c π m τ y) : π g z ∈ generators F c π m τ y := by
  obtain ⟨s, ι, A, φ, e, w, f, x, hι, hc, hw, hy, hf, rfl⟩ := hz
  refine ⟨s, (MulAut.conj g).toMonoidHom.comp ι, A, φ, e, w, (π g).comp f,
    x, ?_, hc, hw, hy, ?_, rfl⟩
  · rw [MonoidHom.comp_apply, hι]
    change g * m * g⁻¹ = m
    rw [Subgroup.mem_center_iff.mp hm g, mul_inv_cancel_right]
  · intro h v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hf h v]
    change π (g * ι h * g⁻¹) (π g (f v)) = π g (π (ι h) (f v))
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Module.End.mul_apply]

theorem span_eq_top (hm : m ∈ Subgroup.center T) (hir : π.IsIrreducible)
    (hz : ∃ z ∈ generators F c π m τ y, z ≠ 0) :
    Submodule.span ℂ (generators F c π m τ y) = ⊤ := by
  let X := Submodule.span ℂ (generators F c π m τ y)
  let Y : Subrepresentation π := {
    toSubmodule := X
    apply_mem_toSubmodule g := by
      intro x hx
      have he : X ≤ X.comap (π g) := Submodule.span_le.mpr
        fun _ h => Submodule.subset_span (translate hm g h)
      exact he hx }
  rcases hir.eq_bot_or_eq_top Y with he | he
  · obtain ⟨z,hz,hn⟩ := hz
    have h : z ∈ Y.toSubmodule := Submodule.subset_span hz
    rw [he] at h
    change z = 0 at h
    exact (hn h).elim
  · exact congrArg Subrepresentation.toSubmodule he

end

/-- For an irreducible Levi representation one occurrence per relevant
block suffices, also when the Levi is disconnected. -/
theorem Occurs.central {k : Kind} {L : Levi k n} {B : Type b} [Field B]
    {K : Type l} [Field K] [Algebra B K] {G : Type g} [Group G] [TopologicalSpace G]
    {U : Frame k n K G} {D : Parabolic G} {τ : Lattice n →+ Additive ℂˣ}
    {π : Representation ℂ D.M V} (ho : Occurs.{u,v,a,b,l,g,d} p L B U D τ π)
    (h : U.Realizes L D B) (hir : π.IsIrreducible) :
    ∀ (y : L.splitCenter) (v : V), π (Frame.eval h y (-1)) v = ((τ y.val).toMul : ℂ) • v := by
  apply classicalGLBlocks.{u,v,a,b,l,g,d} (p := p) L h τ π
  intro i hi
  obtain ⟨m, F, c, hm, hc, hz⟩ := ho i hi
  refine ⟨m, F, c, hm, hc, span_eq_top ?_ hir hz⟩
  let y : L.splitCenter := ⟨block L i, block_mem L i⟩
  have he : m = Frame.eval h y (-1) := Subtype.ext (h.1.1
    (hm.trans ((Frame.represents_eval h y).1 (-1)).symm))
  rw [he]
  exact (Frame.represents_eval h y).2.2

end GLBlocks

theorem padicParameterRealization : PadicParameterRealizationStatement.{u,v,a,b,l,g,d} := by
  intro p _ F E ψ
  obtain ⟨C, _⟩ := (padicScalarData.{u,v} F E ψ).1
  refine ⟨C, ?_⟩
  intro k m n L P S hS A ha R ξ τ M B _ K _ _ G _ _ U D h V _ _ π hir ho
  have hs : S.sign ^ 2 = 1 := by
    cases S with
    | split =>
      ext g
      simp [PadicClassical.Splitting.sign, pow_two]
    | quadratic _ _ _ _ h _ => exact h
  obtain ⟨ht,hc,hd⟩ := matrixWeightPairs A ha R _ M.adjoint
  refine ⟨ht, ⟨S, hS, _, hc, fun β _ => hd β, τ, M.diagram.pin,
    M.diagram.continuous hs, ?_, fun β hb => M.levi β hb (ht β)⟩, rfl, rfl, rfl, rfl,
    ho.central h hir⟩
  exact fun β hb => pinnedRootMatrices _ hs L h.2.1 β _ (M.pinned β hb)

end Langlands.Endoscopy.GenericIntertwining
