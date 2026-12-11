import Langlands.Representation.RealReductive.LanglandsClassification.QuotientByLargestProperSubmodule
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement
import Mathlib.Order.Zorn

/-! # Irreducible quotients of finitely generated Harish-Chandra modules -/

set_option autoImplicit false

noncomputable section

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.GKModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R)

/-- Every nonzero finitely generated Harish-Chandra module has an irreducible quotient. -/
def IrreducibleGKQuotientStatement : Prop :=
  Nontrivial X.Space → X.IsFinitelyGenerated →
    ∃ (Y : GKModule.{u, v, w} R) (q : X.Space →ₗ[ℂ] Y.Space),
      Y.IsIrreducible ∧ X.IsIntertwiner Y q ∧ Function.Surjective q

set_option maxHeartbeats 600000 in
theorem irreducibleGKQuotient : X.IrreducibleGKQuotientStatement := by
  intro hX hFin
  let U := UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
  let ρ := UniversalEnvelopingAlgebra.lift ℂ X.lieAction
  let _ : Module U X.Space := Module.compHom X.Space ρ.toRingHom
  let _ : IsScalarTower ℂ U X.Space := ⟨fun c u x => by
    rw [Algebra.smul_def, mul_smul]
    change ρ (algebraMap ℂ U c) (u • x) = c • (u • x)
    rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
  obtain ⟨⟨s, hs⟩⟩ : Module.Finite U X.Space := hFin
  have hTop : IsCompactElement (⊤ : Submodule U X.Space) :=
    hs ▸ Submodule.finset_span_isCompactElement s
  let S : Set (Submodule U X.Space) :=
    {W | W ≠ ⊤ ∧ ∀ (k : R.maximalCompact) (x : X.Space), x ∈ W → X.compactAction k x ∈ W}
  have hBot : (⊥ : Submodule U X.Space) ∈ S := by
    refine ⟨bot_ne_top, fun k x hx => ?_⟩
    rw [(Submodule.mem_bot U).mp hx, map_zero]
    exact Submodule.zero_mem _
  have hChain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ z ∈ c, ∃ V ∈ S, ∀ b ∈ c, b ≤ V := by
    intro c hcs hc z hz
    have hNonempty : c.Nonempty := ⟨z, hz⟩
    have hDir := hc.directedOn
    refine ⟨sSup c, ⟨?_, ?_⟩, fun _ => le_sSup⟩
    · intro he
      obtain ⟨V, hVc, hV⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hTop c
        hNonempty hDir he.ge
      exact (hcs hVc).1 (top_le_iff.mp hV)
    · intro k x hx
      obtain ⟨V, hVc, hxV⟩ := (Submodule.mem_sSup_of_directed hNonempty hDir).mp hx
      exact le_sSup hVc ((hcs hVc).2 k x hxV)
  obtain ⟨W, _, hMax⟩ := zorn_le_nonempty₀ S hChain ⊥ hBot
  · let W₀ : GKStableSubspaces X.compactAction X.lieAction :=
      ⟨W.restrictScalars ℂ, hMax.1.2, fun Z x hx => by
        have h := W.smul_mem (UniversalEnvelopingAlgebra.ι ℂ Z) hx
        change ρ (UniversalEnvelopingAlgebra.ι ℂ Z) x ∈ W at h
        rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h
        exact h⟩
    let Y := X.quotient W₀
    let q : X.Space →ₗ[ℂ] Y.Space := W₀.val.mkQ
    have hq := X.isIntertwiner_mkQ W₀
    have hsurj := W₀.val.mkQ_surjective
    refine ⟨Y, q, ⟨?_, ?_⟩, hq, hsurj⟩
    · exact Submodule.Quotient.nontrivial_iff.mpr fun h =>
        hMax.1.1 (Submodule.eq_top_iff'.mpr fun x => show x ∈ W₀.val from h ▸ Submodule.mem_top)
    · intro B hBK hBL
      let B₀ : GKStableSubspaces Y.compactAction Y.lieAction := ⟨B, hBK, hBL⟩
      let Z := Y.quotient B₀
      let p : Y.Space →ₗ[ℂ] Z.Space := B.mkQ
      have hp := Y.isIntertwiner_mkQ B₀
      let f := p.comp q
      have hLie (A : R.complexLieAlgebra) (x : X.Space) :
          f (X.lieAction A x) = Z.lieAction A (f x) := calc
        f (X.lieAction A x) = p (Y.lieAction A (q x)) := congrArg p (hq.2 A x)
        _ = Z.lieAction A (f x) := hp.2 A (q x)
      let _ : Module U Z.Space :=
        Module.compHom Z.Space (UniversalEnvelopingAlgebra.lift ℂ Z.lieAction).toRingHom
      let F : X.Space →ₗ[U] Z.Space :=
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun a x =>
            envelopingAction_intertwine X.lieAction Z.lieAction f hLie a x }
      let V := LinearMap.ker F
      have hV (x : X.Space) : x ∈ V ↔ q x ∈ B := Submodule.Quotient.mk_eq_zero B
      have hWV : W ≤ V := by
        intro x hx
        apply (hV x).mpr
        have hx₀ : q x = 0 := (Submodule.Quotient.mk_eq_zero W₀.val).mpr hx
        rw [hx₀]
        exact B.zero_mem
      by_cases hVtop : V = ⊤
      · right
        refine Submodule.eq_top_iff'.mpr fun y => ?_
        obtain ⟨x, rfl⟩ := hsurj y
        exact (hV x).mp (hVtop ▸ Submodule.mem_top)
      · have hVS : V ∈ S := ⟨hVtop, fun k x hx => (hV _).mpr <| by
          rw [show q (X.compactAction k x) = Y.compactAction k (q x) from hq.1 k x]
          exact hBK k _ ((hV x).mp hx)⟩
        have hVW := hMax.2 hVS hWV
        left
        refine le_antisymm (fun y hy => ?_) bot_le
        obtain ⟨x, rfl⟩ := hsurj y
        exact (Submodule.mem_bot ℂ).mpr ((Submodule.Quotient.mk_eq_zero W₀.val).mpr
          (hVW ((hV x).mpr hy)))

end Langlands.RealReductive.GKModule
