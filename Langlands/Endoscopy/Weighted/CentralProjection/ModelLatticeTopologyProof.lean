import Langlands.Endoscopy.Weighted.CentralProjection.ModelLatticeTopology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! # Compact openness by evaluation on cotangent generators -/

open AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme

universe u

variable {R : CommRingCat.{u}} {F : Type u} [Field F] [ValuativeRel F]

private theorem closed_evaluation [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul F V] [T2Space V] {n : ℕ}
    (e : V →ₗ[F] (Fin n → F)) (he : Function.Injective e) : Topology.IsClosedEmbedding e := by
  let _ := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  let _ : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ : NontriviallyNormedField F := Valued.toNontriviallyNormedField F (ValueGroupWithZero F)
  have : CompleteSpace F := inferInstance
  have : FiniteDimensional F V := FiniteDimensional.of_injective e he
  exact LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)

private theorem lift_integral [Algebra R F] (hr : Valuation.Integers (valuation F) R)
    (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom] {n : ℕ}
    (s : Fin n → Lie.identityCotangent G) (hs : Submodule.span R (Set.range s) = ⊤)
    (x : Additive (lieKernel G F)) (hx : ∀ i, valuation F (Lie.kernelFunctional G F x (s i)) ≤ 1) :
    x ∈ modelLattice G F := by
  let inclusion := Algebra.linearMap R F
  let φ := Lie.kernelFunctional G F x
  have hle : ⊤ ≤ inclusion.range.comap φ := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hr.exists_of_le_one (hx i)
  have hφ : ∀ a, φ a ∈ inclusion.range := fun a => hle (Submodule.mem_top (x := a))
  let e := LinearEquiv.ofInjective inclusion hr.hom_inj
  let ψ := e.symm.toLinearMap.comp (φ.codRestrict inclusion.range hφ)
  let z := (Lie.kernelFunctional G R).symm ψ
  refine ⟨z, (Lie.kernelFunctional G F).injective ?_⟩
  change Lie.kernelFunctional G F (Additive.ofMul
    (lieKernelMap G (Algebra.ofId R F) z.toMul)) = _
  rw [Lie.kernelFunctional_naturality, show Lie.kernelFunctional G R z = ψ from
    LinearEquiv.apply_symm_apply _ _]
  exact LinearMap.ext fun a => congrArg Subtype.val
    (e.apply_symm_apply (φ.codRestrict inclusion.range hφ a))

theorem modelLatticeTopology : ModelLatticeTopologyStatement.{u} := by
  intro R F _ _ _ _ _ hr G _ _ _ _ _ _
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := Lie.identityCotangent G)
  let e : Additive (lieKernel G F) →ₗ[F] (Fin n → F) :=
    { toFun := fun x i => Lie.kernelFunctional G F x (s i)
      map_add' := by intros; funext; rw [map_add]; rfl
      map_smul' := by intros; funext; rw [map_smul]; rfl }
  have he : Function.Injective e := by
    intro x y hxy
    exact (Lie.kernelFunctional G F).injective
      (LinearMap.ext_on_range hs (fun i => congrFun hxy i))
  have emb := closed_evaluation e he
  let U : Set F := (valuation F).integer
  have heq : (modelLattice G F : Set (Additive (lieKernel G F))) =
      e ⁻¹' Set.univ.pi (fun _ => U) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ i _
      change valuation F (Lie.kernelFunctional G F
        (Additive.ofMul (lieKernelMap G (Algebra.ofId R F) z.toMul)) (s i)) ≤ 1
      rw [Lie.kernelFunctional_naturality]
      exact hr.map_le_one _
    · exact fun hx => lift_integral hr G s hs x (fun i => hx i (Set.mem_univ i))
  rw [heq]
  have hc : IsCompact U := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have ho : IsOpen U := Valuation.isOpen_integer
  exact ⟨emb.isCompact_preimage (isCompact_univ_pi (fun _ => hc)),
    (isOpen_set_pi Set.finite_univ (fun _ _ => ho)).preimage emb.continuous⟩

end Langlands.Endoscopy.Weighted.CentralProjection
