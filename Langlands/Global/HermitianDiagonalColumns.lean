import Langlands.Global.HermitianDiagonalIsometries

/-! # Compactness from the images of a rational basis -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField Set Topology
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D κ : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D) (hu : ∀ i, IsUnit (c i))
    (b : Basis κ ℚ (ι → D))
section Extension
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "A" => S ⊗[ℚ] D
local notation "X" => (ι → A)
local notation "E" => Module.End S X
local notation "U" => diagonalIsometriesOver θ c S
local notation "σ" => θ.baseChange S
local notation "d" => (fun i => (1:S) ⊗ₜ[ℚ] c i)
local notation "P" => diagonalPair σ d

/-- The rational basis after scalar extension and distribution over the coordinates. -/
def diagonalBasisOver : Basis κ S X := (b.baseChange S).map (diagonalTensorEquiv S)

theorem diagonalBasisOver_apply (j : κ) :
    diagonalBasisOver b S j = fun i => (1:S) ⊗ₜ[ℚ] b j i := by
  rw [diagonalBasisOver,Basis.map_apply,Basis.baseChange_apply,diagonalTensorEquiv_tmul]

variable [Module.Finite ℚ D] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
private local instance : TopologicalSpace A := moduleTopology S A
private local instance : IsModuleTopology S A := ⟨rfl⟩
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing S A
private local instance : T2Space A := (planeCoefficientCoordinates (D := D) S).symm.t2Space
private local instance : TopologicalSpace E := moduleTopology S E
private local instance : IsModuleTopology S E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing S E
private local instance : T2Space E := by
  let a := (Free.chooseBasis S E).equivFun
  let e : E ≃ₜ (Free.ChooseBasisIndex S E → S) :=
    ⟨a.toEquiv, IsModuleTopology.continuous_of_linearMap a.toLinearMap,
      IsModuleTopology.continuous_of_linearMap a.symm.toLinearMap⟩
  exact e.symm.t2Space

include hu in
theorem exists_compact_diagonalIsometriesOver [Fintype κ] {C : Set (ι → S ⊗[ℚ] D)} (hc : IsCompact C) :
    ∃ K : Set U, IsCompact K ∧ ∀ g : U, (∀ j, g.val (fun i => (1:S) ⊗ₜ[ℚ] b j i) ∈ C) → g ∈ K := by
  let a := diagonalBasisOver b S
  let L := a.constr (M' := X) S
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L.toLinearMap
  have hK : IsCompact (L '' univ.pi (fun _ : κ => C)) := (isCompact_univ_pi fun _ => hc).image hL
  have hunit (i : ι) : IsUnit (d i) := (hu i).map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] A)
  let invd := fun i => (↑(hunit i).unit⁻¹ : A)
  let J : E → E := fun f => L (fun j i => invd i * P (f (Pi.single i 1)) (a j))
  have hp : Continuous (Function.uncurry P) := IsModuleTopology.continuous_bilinear_of_finite_left
    (diagonalBilinear σ d)
  have hJ : Continuous J := by
    refine hL.comp (continuous_pi fun j => continuous_pi fun i => continuous_const.mul ?_)
    have he : Continuous (fun f : E => f (Pi.single i 1)) :=
      IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := S) (M₂ := X) (Pi.single i 1))
    exact hp.comp (he.prodMk continuous_const)
  have hleft (i : ι) (x : X) : invd i * P (Pi.single i 1) x = x i := by
    unfold diagonalPair
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,AlgebraInvolution.apply_one,one_mul,← mul_assoc,
        show invd i * d i = 1 from (hunit i).unit.inv_val,one_mul]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  have hadj (g : U) : J g.val.toLinearMap = g.val.symm.toLinearMap := by
    apply a.ext
    intro j
    unfold J L
    rw [Basis.constr_basis]
    funext i
    have he : P (g.val (Pi.single i 1)) (a j) = P (Pi.single i 1) (g.val.symm (a j)) := by
      simpa using g.property (Pi.single i 1) (g.val.symm (a j))
    exact (congrArg (invd i * ·) he).trans (hleft _ _)
  have hcl := Units.isClosedEmbedding_embedProduct.comp (isClosedEmbedding_pairingIsometryGL S P hp)
  have hop : Continuous (MulOpposite.op : E → Eᵐᵒᵖ) := MulOpposite.opHomeomorph.continuous
  refine ⟨_,hcl.isCompact_preimage (hK.prod (hK.image (hop.comp hJ))),?_⟩
  intro g hg
  have hm : g.val.toLinearMap ∈ L '' univ.pi (fun _ : κ => C) := by
    refine ⟨fun j => g.val (a j),fun j _ => ?_,?_⟩
    · change g.val (a j) ∈ C
      rw [show a j = _ from diagonalBasisOver_apply b S j]
      exact hg j
    · apply a.ext
      intro j
      exact a.constr_basis S _ j
  exact ⟨hm,_,hm,congrArg MulOpposite.op (hadj g)⟩
end Extension

local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "G" => adelicDiagonalIsometries θ c
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F

include hu in
theorem exists_compact_diagonal_columns [Module.Finite ℚ D] [Fintype κ]
    {C : Set (adelicDiagonalSpace ι D)} (hc : IsCompact C) :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, (∀ j, diagonalApply θ c g (diagonalVector (b j)) ∈ C) →
      g ∈ K := by
  obtain ⟨R,hr,hR⟩ := exists_compact_diagonalIsometriesOver θ c hu b ℝ (hc.image continuous_fst)
  obtain ⟨B,hb,hB⟩ := exists_compact_diagonalIsometriesOver θ c hu b Af (hc.image continuous_snd)
  exact ⟨_,hr.prod hb,fun g h => ⟨hR g.1 (fun j => mem_image_of_mem _ (h j)),
    hB g.2 (fun j => mem_image_of_mem _ (h j))⟩⟩

end Langlands.Global.WeilSiegel
