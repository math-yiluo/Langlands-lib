import Langlands.Representation.RealReductive.CompactEnvelopingInductionProjectiveStatement
import Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalProof
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Representation.Archimedean.InvariantPairingRepresentability
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors

/-! # Projectivity and generation by compact enveloping induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open FiniteVectors CompactEnvelopingInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem compact_span_tangent :
    Submodule.span ℂ {Z : R.kAlgebra | ∃ γ, R.compactPair.IsTangent γ Z} = ⊤ := by
  let i := R.kAlgebra.toSubmodule.subtype
  let s := {Z : R.kAlgebra | ∃ γ, R.compactPair.IsTangent γ Z}
  have himage : i '' s = {Z | ∃ γ, R.harishChandraPair.IsTangent γ Z} := by
    ext X
    constructor
    · rintro ⟨Z, ⟨γ, hγ⟩, rfl⟩
      exact ⟨γ, hγ⟩
    · rintro ⟨γ, hγ⟩
      exact ⟨⟨X, R.harishChandraPair_isCompatible.tangent_mem_kAlgebra γ X hγ⟩, ⟨γ, hγ⟩, rfl⟩
  apply Submodule.map_injective_of_injective R.kAlgebra.toSubmodule.injective_subtype
  change (Submodule.span ℂ s).map i = Submodule.map i ⊤
  rw [Submodule.map_span, himage, R.harishChandraPair_isCompatible.span_tangent,
    Submodule.map_top, Submodule.range_subtype]
  rfl

private theorem compactLieIntertwines (E : ModuleRep.{v, u, w} R.compactPair)
    (X : GKModule.{u, v, w'} R) (t : E.Space →ₗ[ℂ] X.Space)
    (hK : ∀ k e, t (E.groupAction k e) = X.compactAction k (t e))
    (Z : R.kAlgebra) (e : E.Space) :
    t (E.lieAction Z e) = X.lieAction (Z : R.complexLieAlgebra) (t e) := by
  have hZ : Z ∈ Submodule.span ℂ {Y : R.kAlgebra | ∃ γ, R.compactPair.IsTangent γ Y} :=
    compact_span_tangent (R := R) ▸ Submodule.mem_top
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨γ, hγ⟩ := hZ
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    rw [map_sub, sub_eq_zero]
    have h₁ := E.isGKModule.2.2.1 γ Z hγ e (ℓ.comp t)
    have h₂ := X.compatible.2.2.1 γ (Z : R.complexLieAlgebra) hγ (t e) ℓ
    exact h₁.unique (h₂.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrArg ℓ (hK (γ s) e)))
  | zero => simp
  | add Z W _ _ hZ hW =>
    change t (E.lieAction (Z + W) e) = X.lieAction ((Z : R.complexLieAlgebra) + W) (t e)
    simp only [map_add, LinearMap.add_apply, hZ, hW]
  | smul c Z _ hZ =>
    change t (E.lieAction (c • Z) e) = X.lieAction (c • (Z : R.complexLieAlgebra)) (t e)
    simp only [map_smul, LinearMap.smul_apply, hZ]

private def orbitModule (X : GKModule.{u, v, w} R) (x : X.Space) :
    ModuleRep.{v, u, w} R.compactPair := by
  let S := orbitSubrepresentation X.compactAction x
  have hS (Z : R.kAlgebra) (y : X.Space) (hy : y ∈ S.toSubmodule) :
      (X.lieAction.comp R.kAlgebra.incl) Z y ∈ S.toSubmodule :=
    orbitSpan_le X.compactAction y S hy
      (IsGKModule.lie_mem_orbitSpan R.harishChandraPair_isCompatible X.compatible Z.2 y)
  let d := restrictLieAction (X.lieAction.comp R.kAlgebra.incl) S.toSubmodule hS
  refine {
    Space := S.toSubmodule
    groupAction := S.toRepresentation
    lieAction := d
    isGKModule := ?_ }
  let : Module.Finite ℂ S.toSubmodule := X.compatible.1 x
  refine ⟨fun y => ?_, fun y ℓ => ?_, fun γ Z hγ y ℓ => ?_, fun k Z y => ?_⟩
  · change Module.Finite ℂ (orbitSpan S.toRepresentation y)
    infer_instance
  · obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    rw [← hℓ']
    exact X.compatible.2.1 y ℓ'
  · obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    rw [← hℓ']
    exact X.compatible.2.2.1 γ (Z : R.complexLieAlgebra) hγ y ℓ'
  · exact Subtype.ext (X.compatible.2.2.2 k (Z : R.complexLieAlgebra) y)

/-- Compact enveloping induction is projective and supplies finite-coefficient covers
of irreducible modules. -/
theorem compactEnvelopingInductionProjective (R : RealReductiveGroup 𝔸 G) :
    CompactEnvelopingInductionProjectiveStatement.{u, v, w, w', w''} R := by
  constructor
  · intro E X Y q hq hsurj f hf
    let t := f.comp (InducedAlgebraModule.generator (compactInclusion R) (coefficientAction E))
    have ht (k : R.maximalCompact) (e : E.Space) :
        t (E.groupAction k e) = Y.compactAction k (t e) := by
      change f (tensor E 1 (E.groupAction k e)) = Y.compactAction k (f (tensor E 1 e))
      simpa only [groupAction_tensor, map_one] using hf.1 k (tensor E 1 e)
    let qK := q.intertwiningMap_of_isIntertwiningMap X.compactAction Y.compactAction hq.1
    let tK := t.intertwiningMap_of_isIntertwiningMap E.groupAction Y.compactAction ht
    let qM := Representation.IntertwiningMap.equivLinearMapAsModule _ _ qK
    let tM := Representation.IntertwiningMap.equivLinearMapAsModule _ _ tK
    let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
    let : IsSemisimpleModule (MonoidAlgebra ℂ R.maximalCompact) X.compactAction.asModule :=
      KFiniteDual.isSemisimpleModule X.compatible.1 X.compatible.2.1
    obtain ⟨sM, hsM⟩ := IsSemisimpleModule.lifting_property qM hsurj tM
    let s := (Representation.IntertwiningMap.equivLinearMapAsModule E.groupAction X.compactAction).symm sM
    have hs (e : E.Space) : q (s e) = t e := LinearMap.congr_fun hsM e
    obtain ⟨g, hg, _⟩ := compactEnvelopingInductionUniversal R E X s.toLinearMap
      s.isIntertwining (compactLieIntertwines E X s.toLinearMap s.isIntertwining)
    refine ⟨g, ⟨hg.1, hg.2.1⟩, ?_⟩
    apply (compactEnvelopingInductionUniversal R E Y t ht (compactLieIntertwines E Y t ht)).unique
    · refine ⟨fun k a => ?_, fun Z a => ?_, fun e => ?_⟩
      · simp only [LinearMap.comp_apply, hg.1, hq.1]
      · simp only [LinearMap.comp_apply, hg.2.1, hq.2]
      · rw [LinearMap.comp_apply, hg.2.2]
        exact hs e
    · exact ⟨hf.1, hf.2, fun _ => rfl⟩
  · intro X hX
    let : Nontrivial X.Space := hX.1
    obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
    let E := orbitModule X x
    let t : E.Space →ₗ[ℂ] X.Space := (orbitSpan X.compactAction x).subtype
    obtain ⟨p, hp, _⟩ := compactEnvelopingInductionUniversal R E X t
      (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨E, X.compatible.1 x, p, ⟨hp.1, hp.2.1⟩, ?_⟩
    apply InvariantPairing.surjective_of_isIrreducibleGKModule hX p hp.1 hp.2.1
    intro hzero
    let e : E.Space := ⟨x, self_mem_orbitSpan X.compactAction x⟩
    have hval := hp.2.2 e
    rw [hzero, LinearMap.zero_apply] at hval
    exact hx hval.symm

end Langlands.RealReductive
