import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Lattice
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Tensor

/-! # Equivariant lifting of maps from a cohomologically trivial module -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

open CentreLattice InducedCentre Multiplicative Tate

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module
attribute [local instance] evaluationTopology points_group charMonoid charModule latticeModule
local notation "R₀" => (IntegralScalar : Type)
local notation "Z" => Additive ℂˣ
attribute [local instance] complexUnitsScalarModule

variable {G Γ M : Type} [Group G] [Fintype G] [Group Γ] [Fintype Γ] [AddCommGroup M]
  (B : Rep.{0} R₀ G)

local notation "C" => Points M
local notation "Q" => normalized (Points M) Γ
local notation "V" => Γ → Points M
local notation "D" => lattice Γ M

/-- The pairing defined by a homomorphism into the normalized quotient. -/
private def evaluate (l : B →+ Additive Q) : TensorProduct R₀ B D →ₗ[R₀] Z :=
  TensorProduct.lift (PGroupVanishing.integralLinear (M := B) (N := D →ₗ[R₀] Z)
    (show B →+ (D →ₗ[R₀] Z) from
      { toFun := fun b => PGroupVanishing.integralLinear (M := D) (N := Z)
          ((AddMonoidHom.eval (l b)).comp (lattice Γ M).toAddSubgroup.subtype)
        map_zero' := by
          apply LinearMap.ext
          intro d
          change d.val (l 0) = 0
          rw [map_zero, map_zero]
        map_add' := by
          intro b b'
          apply LinearMap.ext
          intro d
          change d.val (l (b + b')) = d.val (l b) + d.val (l b')
          rw [map_add, map_add] }))

omit [Fintype G] in
private theorem evaluate_tmul (l : B →+ Additive Q) (b : B) (d : D) :
    evaluate B l (b ⊗ₜ[R₀] d) = d.val (l b) := by rw [evaluate, TensorProduct.lift.tmul]; rfl

/-- Read a character of the tensor on all the evaluation vectors. -/
private def readValues (t : TensorProduct R₀ B D →+ Z) (b : B) (a : Γ) : C :=
  (t.comp (((TensorProduct.mk R₀ B D) b).toAddMonoidHom.comp (ev Γ M a))).toMultiplicativeLeft

variable (q : G →* Γ) [MulDistribMulAction Γ (Points M)]
  (ha : ∀ γ : Γ, ∃ a : M ≃+ M, ∀ x : Points M, γ • x = x.comp a.toAddMonoidHom.toMultiplicative)

/-- Inverse translation on the product, applied to the values at a translated argument. -/
private def term (t : TensorProduct R₀ B D →+ Z) (b : B) (g : G) (a : Γ) : C :=
  readValues B t (B.ρ g b) (a * q g⁻¹)

private def evalProject (a : Γ) (m : M) : (V) →* ℂˣ :=
  (MonoidHom.eval (ofAdd m)).comp ((Pi.evalMonoidHom (fun _ : Γ => C) a).comp
    ((Q).subtype.comp (project C Γ)))

omit [Fintype G] in
private theorem term_project (t : TensorProduct R₀ B D →+ Z) (b : B) (a : Γ) (m : M) (g : G) :
    Additive.ofMul (evalProject a m (term B q t b g)) =
      t (B.ρ g b ⊗ₜ[R₀] (evaluationRep q ha).ρ g (ev Γ M a m)) := by
  obtain ⟨s, hs⟩ := ha a
  have he : (show D from (evaluationRep q ha).ρ g (ev Γ M a m)) =
      ev Γ M (a * q g⁻¹) m - ev Γ M (1 * q g⁻¹) (s m) := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul ((x.toMul.val (a * q g⁻¹) / (a • x.toMul.val (1 * q g⁻¹))) (ofAdd m)) = _
    rw [hs]
    rfl
  refine Eq.trans ?_ (congrArg (fun d : D => t (B.ρ g b ⊗ₜ[R₀] d)) he).symm
  rw [TensorProduct.tmul_sub, map_sub]
  change Additive.ofMul ((term B q t b g a / (a • term B q t b g 1)) (ofAdd m)) = _
  rw [hs]
  rfl

private def averaged (t : TensorProduct R₀ B D →+ Z) : B →+ Additive (V) where
  toFun b := Additive.ofMul (∏ g, term B q t b g)
  map_zero' := by
    change (∏ g, term B q t 0 g) = 1
    apply Finset.prod_eq_one
    intro g _
    funext a
    apply MonoidHom.ext
    intro m
    change (t (B.ρ g 0 ⊗ₜ[R₀] ev Γ M (a * q g⁻¹) m.toAdd)).toMul = 1
    rw [map_zero, TensorProduct.zero_tmul, map_zero]
    rfl
  map_add' := by
    intro b b'
    change (∏ g, term B q t (b + b') g) = (∏ g, term B q t b g) * (∏ g, term B q t b' g)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    funext a
    apply MonoidHom.ext
    intro m
    change (t (B.ρ g (b + b') ⊗ₜ[R₀] ev Γ M (a * q g⁻¹) m.toAdd)).toMul = _
    rw [map_add, TensorProduct.add_tmul, map_add]
    rfl

omit [MulDistribMulAction Γ (Points M)] in
private theorem averaged_equivariant (t : TensorProduct R₀ B D →+ Z) (b : B) (g : G) (a : Γ) :
    (averaged B q t (B.ρ g b)).toMul a = (averaged B q t b).toMul (a * q g) := by
  change (∏ h, term B q t (B.ρ g b) h) a = (∏ h, term B q t b h) (a * q g)
  rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (Equiv.mulRight g)
    (fun h => term B q t b h (a * q g))]
  apply Finset.prod_congr rfl
  intro h _
  simp [term, mul_assoc]

variable [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B]

omit [MulDistribMulAction Γ (Points M)] [IsTopologicalAddGroup B] [T2Space B] in
private theorem continuous_averaged (hc : ∀ g, Continuous (B.ρ g)) (t : TensorProduct R₀ B D →+ Z)
    (ht : ∀ x, Continuous (fun b : B => t (b ⊗ₜ[R₀] x))) : Continuous (averaged B q t) := by
  change Continuous (fun b : B => ∏ g, term B q t b g)
  apply continuous_pi
  intro a
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  change Continuous (fun b : B => (∏ g, term B q t b g) a (ofAdd m))
  simp only [Finset.prod_apply, MonoidHom.finsetProd_apply]
  apply continuous_finsetProd
  intro g _
  exact (ht (ev Γ M (a * q g⁻¹) m)).comp (hc g)

set_option maxHeartbeats 900000 in
include ha in
/-- Apply character factorization to the evaluation pairing, then sum translates.
The resulting lift is exact on normalized representatives. -/
theorem lift_equivariant [Module.Finite ℤ M] [Module.Free ℤ M]
    {I : Type} [AddCommGroup I] (d : B →+ I) (hd : Factors d)
    (hc : ∀ g, Continuous (B.ρ g)) (hu : ∀ g b, d b = 0 → d (B.ρ g b) = 0)
    (hB : IsCohomologicallyTrivial B) (l : B →+ Additive Q) (hl : Continuous l)
    (he : letI := quotientAction q C
          ∀ g b, (l (B.ρ g b)).toMul = g • (l b).toMul) :
    ∃ u : B →+ Additive (V), Continuous u ∧
      (∀ g b a, (u (B.ρ g b)).toMul a = (u b).toMul (a * q g)) ∧
      ∀ b, project C Γ (u b).toMul = (l b).toMul := by
  let := quotientAction q C
  let L := evaluationRep q ha
  have hL := lattice_finite_free Γ M
  have : Module.Finite R₀ L := hL.1
  have : Module.Free R₀ L := hL.2
  have hf (x : D) : Continuous (fun b => evaluate B l (b ⊗ₜ[R₀] x)) := by
    simp only [evaluate_tmul]
    exact (continuous_lattice Γ M x).comp hl
  have hi (g : G) (b : B) (x : D) : evaluate B l (B.ρ g b ⊗ₜ[R₀] L.ρ g x) =
      evaluate B l (b ⊗ₜ[R₀] x) := by
    rw [evaluate_tmul, evaluate_tmul]
    change x.val (Additive.ofMul (g⁻¹ • (l (B.ρ g b)).toMul)) = x.val (l b)
    rw [he, inv_smul_smul]
    rfl
  obtain ⟨t, ht, htf⟩ := norm_pairing B L d hd hc hu hB (evaluate B l) hf hi
  refine ⟨averaged B q t, continuous_averaged B q hc t ht, fun g b =>
    averaged_equivariant B q t b g, fun b => ?_⟩
  apply Subtype.ext
  funext a
  apply MonoidHom.ext
  intro m
  apply Additive.ofMul.injective
  change Additive.ofMul (evalProject a m.toAdd (∏ g, term B q t b g)) =
    (ev Γ M a m.toAdd).val (l b)
  rw [map_prod, ofMul_prod, ← evaluate_tmul]
  refine Eq.trans ?_ (htf (b ⊗ₜ[R₀] ev Γ M a m.toAdd))
  rw [Representation.norm, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro g _
  change _ = t (TensorProduct.map (B.ρ g) (L.ρ g) (b ⊗ₜ[R₀] ev Γ M a m.toAdd))
  rw [TensorProduct.map_tmul]
  exact term_project B q ha t b a m.toAdd g

end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
