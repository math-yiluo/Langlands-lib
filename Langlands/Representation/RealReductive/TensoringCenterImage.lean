import Langlands.Representation.Archimedean.FiniteLieTensor
import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Finite-dimensional center images in tensoring -/

noncomputable section

set_option autoImplicit false

open UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.Algebra

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  (ρ : A →ₐ[k] Module.End k V)

/-- The restriction of an algebra representation to the center of the algebra. -/
abbrev centerAction : Subalgebra.center k A →ₐ[k] Module.End k V :=
  ρ.comp (Subalgebra.center k A).val

/-- The image of the center under evaluation at a vector. -/
def centerOrbit (v : V) : Submodule k V :=
  LinearMap.range ((LinearMap.applyₗ (R := k) v).comp (centerAction ρ).toLinearMap)

/-- A central operator is determined by its values on a finite set of algebra generators
of the module, so finite-dimensional central orbits give a finite-dimensional center image. -/
theorem finiteDimensional_range_centerAction
    (hV : letI := Module.compHom V ρ.toRingHom; Module.Finite A V)
    (hfinite : ∀ v, FiniteDimensional k (centerOrbit ρ v)) :
    FiniteDimensional k (centerAction ρ).range := by
  let := Module.compHom V ρ.toRingHom
  obtain ⟨S, hS⟩ := hV.fg_top
  let B := (centerAction ρ).range
  have (s : S) : FiniteDimensional k (centerOrbit ρ (s : V)) := hfinite s
  let φ : B →ₗ[k] (∀ s : S, centerOrbit ρ (s : V)) :=
    LinearMap.pi fun s =>
      ((LinearMap.applyₗ (R := k) (s : V)).comp B.val.toLinearMap).codRestrict _ fun T => by
        obtain ⟨z, hz⟩ := T.2
        exact ⟨z, congrArg (fun R : Module.End k V => R s) hz⟩
  apply FiniteDimensional.of_injective φ
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  have hcomm (a : A) : Commute T.val (ρ a) := by
    obtain ⟨z, hz⟩ := T.2
    rw [← hz]
    have hz' : Commute (z : A) a := (Subalgebra.mem_center_iff.mp z.2 a).symm
    exact hz'.map ρ
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ Submodule.span A (S : Set V) := hS ▸ Submodule.mem_top
  change T.val v = 0
  induction hv using Submodule.span_induction with
  | mem v hv =>
      exact congrArg (fun f : ∀ s : S, centerOrbit ρ (s : V) => (f ⟨v, hv⟩).val) hT
  | zero => exact map_zero _
  | add v w hv hw ihv ihw => rw [map_add, ihv, ihw, add_zero]
  | smul a v hv ih =>
      change T.val (ρ a v) = 0
      rw [← Module.End.mul_apply, (hcomm a).eq, Module.End.mul_apply, ih, map_zero]

end Langlands.Algebra

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
  Langlands.Archimedean Langlands.Archimedean.BGChase Langlands.FiniteVectors

universe u v w

section Irreducible

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- The compatibility of the compact group and Lie algebra actions extends to the
enveloping algebra. -/
theorem IsGKModule.envelopingAction_equivariant (hGK : R.IsGKModule ρ dπ)
    (k : R.maximalCompact) (a : U) (x : V) :
    ρ k (lift ℂ dπ a x) = lift ℂ dπ (R.envelopingAdjoint (k : G) a) (ρ k x) := by
  have hAdjoint (X : R.complexLieAlgebra) : R.pairAdjoint k X = R.complexAdjoint (k : G) X := by
    induction X using TensorProduct.inductionOn with
    | tmul z X => rfl
    | add X Y hX hY => rw [map_add, map_add, hX, hY]
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℂ R.complexLieAlgebra t = a :=
    RingCon.mkₐ_surjective (α := ℂ) _ a
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap c =>
    simp only [AlgHom.commutes, AlgEquiv.commutes, Module.algebraMap_end_apply, map_smul]
  | «ι» X =>
    change ρ k (lift ℂ dπ (ι ℂ X) x) =
      lift ℂ dπ (R.envelopingAdjoint (k : G) (ι ℂ X)) (ρ k x)
    rw [lift_ι_apply, R.envelopingAdjoint_ι, lift_ι_apply, ← hAdjoint, hGK.2.2.2 k X,
      R.harishChandraPair_ad]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]

/-- The compact orbit span of a nonzero vector generates an irreducible Harish-Chandra
module over the enveloping algebra. In particular the module is finitely generated. -/
theorem moduleFinite_of_isIrreducibleGKModule (hGK : R.IsGKModule ρ dπ)
    (hirr : IsIrreducibleGKModule ρ dπ) : letI := representationModule dπ; Module.Finite U V := by
  let := representationModule dπ
  let : IsScalarTower ℂ U V := IsScalarTower.of_algebraMap_smul fun c x => by
    change lift ℂ dπ (algebraMap ℂ U c) x = c • x
    rw [AlgHom.commutes]
    rfl
  have := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let W := orbitSubrepresentation ρ v
  let P := Submodule.span U (W.toSubmodule : Set V)
  have hK (k : R.maximalCompact) (x : V) (hx : x ∈ P) : ρ k x ∈ P := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
        exact Submodule.subset_span (W.apply_mem_toSubmodule k hx)
    | zero => rw [map_zero]; exact P.zero_mem
    | add x y hx hy ihx ihy => rw [map_add]; exact P.add_mem ihx ihy
    | smul a x hx ih =>
        change ρ k (lift ℂ dπ a x) ∈ P
        rw [IsGKModule.envelopingAction_equivariant hGK k a x]
        exact P.smul_mem (R.envelopingAdjoint (k : G) a) ih
  have hLie (X : R.complexLieAlgebra) (x : V) (hx : x ∈ P) : dπ X x ∈ P := by
    have h := P.smul_mem (ι ℂ X) hx
    change lift ℂ dπ (ι ℂ X) x ∈ P at h
    rwa [lift_ι_apply] at h
  have hvP : v ∈ P := Submodule.subset_span (self_mem_orbitSpan ρ v)
  have htop : P = ⊤ := by
    rcases hirr.2 (P.restrictScalars ℂ) hK hLie with hb | ht
    · have h : v ∈ P.restrictScalars ℂ := hvP
      rw [hb, Submodule.mem_bot] at h
      exact (hv h).elim
    · exact eq_top_iff.mpr fun x _ => (show x ∈ P.restrictScalars ℂ from ht ▸ Submodule.mem_top)
  have : FiniteDimensional ℂ W.toSubmodule := hGK.1 v
  obtain ⟨S, hS⟩ := Submodule.FG.of_finite (N := W.toSubmodule)
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  have hspan : W.toSubmodule ≤ (Submodule.span U (S : Set V)).restrictScalars ℂ := by
    rw [← hS]
    exact Submodule.span_le.mpr fun _ h => Submodule.subset_span h
  exact htop ▸ Submodule.span_le.mpr hspan

end Irreducible

section Tensor

variable {L V W : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Finite generation for `tensorLieAction`, using the finite-generation theorem for the
same Lie action on pure tensors, expressed as `tensorLie`. -/
theorem moduleFinite_tensorLieAction (dπ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hπ : letI := representationModule dπ; Module.Finite (UniversalEnvelopingAlgebra ℂ L) V) :
    letI := representationModule (tensorLieAction dπ dF)
    Module.Finite (UniversalEnvelopingAlgebra ℂ L) (V ⊗[ℂ] W) := by
  have h : tensorLieAction dπ dF = tensorLie dπ dF := by
    ext X x y
    change tensorLieAction dπ dF X (x ⊗ₜ[ℂ] y) = tensorLie dπ dF X (x ⊗ₜ[ℂ] y)
    rw [tensorLieAction_tmul, tensorLie_tmul]
  rw [h]
  exact moduleFinite_tensorLie dπ dF hπ

end Tensor

end Langlands.RealReductive
