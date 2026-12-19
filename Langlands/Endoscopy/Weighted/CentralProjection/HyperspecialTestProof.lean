import Langlands.Endoscopy.Weighted.CentralProjection.HyperspecialTest
import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominatorProof
import Langlands.Endoscopy.Weighted.CentralProjection.ToralValuationProof

/-! # Descent of the integral Lie test and removal of the central term -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe u i v

variable {R : CommRingCat.{u}} {F S E : Type u} [Field F] [CommRing S] [Field E]
  [Algebra R F] [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
  [ValuativeRel E] {f : F →ₐ[R] E}
  {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]

private theorem integral_iff_functional (hr : Valuation.Integers ((valuation E).comap f.toRingHom) R)
    (x : Additive (lieKernel G F)) : x ∈ modelLattice G F ↔
    ∀ a, valuation E (f (Lie.kernelFunctional G F x a)) ≤ 1 := by
  constructor
  · rintro ⟨z, rfl⟩ a
    change valuation E (f (Lie.kernelFunctional G F
      (Additive.ofMul (lieKernelMap G (Algebra.ofId R F) z.toMul)) a)) ≤ 1
    rw [Lie.kernelFunctional_naturality]
    exact hr.map_le_one _
  · intro h
    let φ := Lie.kernelFunctional G F x
    have h' (a : Lie.identityCotangent G) : ∃ r : R, algebraMap R F r = φ a :=
      hr.exists_of_le_one (r := φ a) (h a)
    choose g hg using h'
    let ψ : Lie.identityCotangent G →ₗ[R] R :=
      { toFun := g
        map_add' := fun a b => hr.hom_inj (by rw [map_add, hg, hg, hg, map_add])
        map_smul' := fun r a => hr.hom_inj (by
          change algebraMap R F (g (r • a)) = algebraMap R F (r * g a)
          rw [map_mul, hg, hg, map_smul, Algebra.smul_def]) }
    let z := (Lie.kernelFunctional G R).symm ψ
    refine ⟨z, (Lie.kernelFunctional G F).injective ?_⟩
    change Lie.kernelFunctional G F (Additive.ofMul
      (lieKernelMap G (Algebra.ofId R F) z.toMul)) = _
    rw [Lie.kernelFunctional_naturality, show Lie.kernelFunctional G R z = ψ from
      LinearEquiv.apply_symm_apply _ _]
    exact LinearMap.ext hg

private theorem integral_iff_generators (hr : Valuation.Integers ((valuation E).comap f.toRingHom) R)
    (hs : Valuation.Integers (valuation E) S) {X : Type v} [AddCommGroup X] {I : Type i}
    (c : CotangentGenerators G S X I) (x : Additive (lieKernel G F)) :
    x ∈ modelLattice G F ↔
      (∀ χ, valuation E (c.toral f x χ) ≤ 1) ∧ (∀ a, valuation E (c.rootCoord f x a) ≤ 1) := by
  rw [integral_iff_functional hr]
  let φ := cotangentEval S f x
  have smul (r : S) (t) (ht : valuation E (φ t) ≤ 1) : valuation E (φ (r • t)) ≤ 1 := by
    rw [map_smul, Algebra.smul_def, map_mul]
    exact mul_le_one' (hs.map_le_one _) ht
  have add (a b) (ha : valuation E (φ a) ≤ 1) (hb : valuation E (φ b) ≤ 1) :
      valuation E (φ (a + b)) ≤ 1 := by
    rw [map_add]
    exact ((valuation E).map_add _ _).trans (max_le ha hb)
  have one (a : Lie.identityCotangent G) :
      φ (1 ⊗ₜ[R] a) = f (Lie.kernelFunctional G F x a) :=
    LinearMap.liftBaseChange_one_tmul _ _ _
  constructor
  · intro h
    have all (t : S ⊗[R] Lie.identityCotangent G) : valuation E (φ t) ≤ 1 := by
      induction t using TensorProduct.inductionOn with
      | tmul r a =>
        simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
          smul r (1 ⊗ₜ[R] a) (one a ▸ h a)
      | add a b ha hb => exact add a b ha hb
    exact ⟨fun χ => all (c.torus χ), fun a => all (c.root a)⟩
  · rintro ⟨ht, hu⟩ a
    rw [← one]
    have hmem : 1 ⊗ₜ[R] a ∈ Submodule.span S (Set.range c.torus ∪ Set.range c.root) := by
      rw [c.span]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun t _ => valuation E (φ t) ≤ 1) ?_ (by simp)
      (fun a b _ _ => add a b) (fun r a _ => smul r a) hmem
    rintro _ (⟨χ, rfl⟩ | ⟨i, rfl⟩)
    · exact ht χ
    · exact hu i

theorem hyperspecialTest : HyperspecialTestStatement.{u,i,v} := by
  intro R F S E _ _ _ _ _ _ _ _ _ f hr hs G _
  refine ⟨fun c x => integral_iff_generators hr hs c x, ?_⟩
  intro C _ j p _ hp D hD c b hj
  obtain ⟨hn, hl⟩ := (isogenyDenominator.{i,v,v,0,0} p hp).2 D hD
  have hu := (toralValuation.{u,v} (E := E) p).1 _ hn
  have cover (y : Additive (lieKernel C F)) :
      Lie.targetMapLinear j F y ∈ modelLattice G F ↔ y ∈ modelLattice C F := by
    rw [integral_iff_generators hr hs c, integral_iff_generators hr hs b, (hj y).2]
    refine and_congr_left' ⟨?_, ?_⟩
    · intro h ψ
      obtain ⟨χ, hχ⟩ := hl (0, ψ)
      have h' := h χ
      rw [(hj y).1, hχ] at h'
      change valuation E (b.toral f y (Nat.card D.datum.flip.weylGroup • ψ)) ≤ 1 at h'
      rw [map_nsmul, nsmul_eq_mul, map_mul, hu, one_mul] at h'
      exact h'
    · intro h χ
      rw [(hj y).1]
      exact h _
  refine ⟨AddSubgroup.ext fun y => (cover y).symm, ?_⟩
  intro z a hz ha
  have hmem : z ∈ modelLattice G F := by
    rw [integral_iff_generators hr hs c, hz.2]
    refine ⟨fun χ => ?_, by simp⟩
    rw [hz.1]
    exact (ha _).le
  refine ⟨hmem, fun y => ?_⟩
  rw [← cover]
  exact (modelLattice G F).add_mem_cancel_left hmem

end Langlands.Endoscopy.Weighted.CentralProjection
