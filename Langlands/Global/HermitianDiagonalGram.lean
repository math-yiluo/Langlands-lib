import Langlands.Global.HermitianDiagonalInduction

/-! # Compact bounds for Gram entries of adelic diagonal forms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField Set Topology
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicDiagonalSpace ι D
local notation "G" => adelicDiagonalIsometries θ c
local notation "P" S => diagonalPair (θ.baseChange S) (fun i => (1 : S) ⊗ₜ[ℚ] c i)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩

/-- The full algebra-valued pairing at the two adelic factors. -/
def adelicDiagonalPair (x y : Z) : A × F :=
  ((P ℝ) x.1 y.1, (P Af) x.2 y.2)

theorem adelicDiagonalPair_apply (g : G) (x y : Z) :
    adelicDiagonalPair θ c (diagonalApply θ c g x) (diagonalApply θ c g y) =
      adelicDiagonalPair θ c x y :=
  Prod.ext (g.1.property x.1 y.1) (g.2.property x.2 y.2)

theorem adelicDiagonalPair_rational (g : G) (x y : ι → D) :
    adelicDiagonalPair θ c (diagonalApply θ c g (diagonalVector x))
      (diagonalApply θ c g (diagonalVector y)) =
      ((1 : ℝ) ⊗ₜ[ℚ] diagonalPair θ c x y, (1 : Af) ⊗ₜ[ℚ] diagonalPair θ c x y) := by
  rw [adelicDiagonalPair_apply]
  have hr := diagonalPair_tmul θ c ℝ 1 1 x y
  have hf := diagonalPair_tmul θ c Af 1 1 x y
  rw [one_mul] at hr hf
  exact Prod.ext hr hf

variable [Module.Finite ℚ D]

theorem continuous_adelicDiagonalPair : Continuous (Function.uncurry (adelicDiagonalPair θ c)) := by
  have hr : Continuous (Function.uncurry (P ℝ)) := IsModuleTopology.continuous_bilinear_of_finite_left
    (diagonalBilinear (θ.baseChange ℝ) (fun i => (1 : ℝ) ⊗ₜ[ℚ] c i))
  have hf : Continuous (Function.uncurry (P Af)) := IsModuleTopology.continuous_bilinear_of_finite_left
    (diagonalBilinear (θ.baseChange Af) (fun i => (1 : Af) ⊗ₜ[ℚ] c i))
  exact (hr.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    (hf.comp (continuous_fst.snd.prodMk continuous_snd.snd))

/-- The finite set of allowed entries depends only on the compact set, even as
both the rational vectors and the common isometry vary. -/
theorem exists_finite_diagonalGram {C : Set (adelicDiagonalSpace ι D)} (hC : IsCompact C) :
    ∃ S : Set D, S.Finite ∧ ∀ (g : G) (x y : ι → D),
      diagonalApply θ c g (diagonalVector x) ∈ C →
      diagonalApply θ c g (diagonalVector y) ∈ C → diagonalPair θ c x y ∈ S := by
  have h := (hC.prod hC).image (continuous_adelicDiagonalPair θ c)
  refine ⟨_, finite_rational_levels (h.image continuous_fst) (h.image continuous_snd), ?_⟩
  intro g x y hx hy
  have hm : ((1 : ℝ) ⊗ₜ[ℚ] diagonalPair θ c x y, (1 : Af) ⊗ₜ[ℚ] diagonalPair θ c x y) ∈
      Function.uncurry (adelicDiagonalPair θ c) '' (C ×ˢ C) :=
    ⟨(_, _), ⟨hx, hy⟩, adelicDiagonalPair_rational θ c g x y⟩
  exact ⟨mem_image_of_mem _ hm, mem_image_of_mem _ hm⟩

private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : T2Space A := (planeCoefficientCoordinates (D := D) ℝ).symm.t2Space
private local instance : LocallyCompactSpace A :=
  (planeCoefficientCoordinates (D := D) ℝ).isClosedEmbedding.locallyCompactSpace
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace

/-- Anisotropy gives a single compact neighborhood packing disjointly against
all isometric images of the rational vector lattice. -/
theorem exists_diagonal_packing (ha : IsAnisotropicDiagonal θ c) :
    ∃ W : Set Z, IsCompact W ∧ W ∈ 𝓝 0 ∧ ∀ (g : G) (x : ι → D) (u v : Z),
      u ∈ W → v ∈ W → diagonalApply θ c g (diagonalVector x) = u - v → x = 0 := by
  obtain ⟨K,hK,h0⟩ := exists_compact_mem_nhds (0 : Z)
  have hd : Continuous (fun z : Z × Z => z.1 - z.2) := continuous_fst.sub continuous_snd
  obtain ⟨S,hS,h⟩ := exists_finite_diagonalGram θ c ((hK.prod hK).image hd)
  let f : Z × Z → A := fun z => (adelicDiagonalPair θ c (z.1 - z.2) (z.1 - z.2)).1
  have hf : Continuous f := ((continuous_adelicDiagonalPair θ c).comp (hd.prodMk hd)).fst
  let T := (fun d : D => (1:ℝ) ⊗ₜ[ℚ] d) '' (S \ {0})
  have ho : IsOpen (f ⁻¹' Tᶜ) := ((hS.sdiff.image _).isClosed.isOpen_compl).preimage hf
  have hzero : f (0,0) = 0 := by simp [f,adelicDiagonalPair,diagonalPair]
  have hn : ((0,0) : Z × Z) ∈ f ⁻¹' Tᶜ := by
    rintro ⟨d,⟨_,hd0⟩,he⟩
    rw [hzero, ← show (1:ℝ) ⊗ₜ[ℚ] (0:D) = 0 by simp] at he
    exact hd0 (Algebra.TensorProduct.includeRight_injective («A» := ℝ) (B := D)
      (algebraMap ℚ ℝ).injective he)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hn)
  obtain ⟨W,hw,hs,hW⟩ := local_compact_nhds (Filter.inter_mem h0 (Filter.inter_mem hU hV))
  refine ⟨W,hW,hw,?_⟩
  intro g x u v hu hv he
  have hx : diagonalApply θ c g (diagonalVector x) ∈ (fun z : Z × Z => z.1 - z.2) '' (K ×ˢ K) :=
    ⟨(u,v), ⟨(hs hu).1,(hs hv).1⟩, he.symm⟩
  apply ha
  by_contra hne
  apply hUV (show (u,v) ∈ U ×ˢ V from ⟨(hs hu).2.1, (hs hv).2.2⟩)
  refine ⟨_, ⟨h g x x hx hx, hne⟩, ?_⟩
  change _ = (adelicDiagonalPair θ c (u-v) (u-v)).1
  rw [← he, adelicDiagonalPair_rational]

end Langlands.Global.WeilSiegel
