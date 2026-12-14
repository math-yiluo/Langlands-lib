import Langlands.Representation.RealReductive.AdjointFlagSectionsStatement
import Langlands.Representation.RealReductive.CompactFlagSectionsProof
import Langlands.Representation.RealReductive.CompactSkewSubgroupProof
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Batteries.Tactic.OpenPrivate

open Langlands.LinearLieGroup Module NormedSpace Topology Filter Set
open Langlands.RealReductive.AdjointEnd Langlands.RealReductive.AdjointCentralizer
open Langlands.LinearAlgebra.WeightedBasis Langlands.Algebra
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

namespace AdjointFlag

section General

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]
    {ι : Type w} [Fintype ι] (b : Basis ι ℂ L) (w : ι → ℝ)

local notation "E" => Module.End ℂ L
local notation "H" => centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
local notation "hc" => isClosed_centralizerGroup (L := L) (LieAlgebra.center ℂ L : Set L) ∅

private theorem ad_mem (x : L) : LieAlgebra.ad ℂ L x ∈ lieSubmodule H hc := by
  rw [mem_lieSubmodule]
  intro t
  have he : t • LieAlgebra.ad ℂ L x = LieAlgebra.ad ℂ L ((t : ℂ) • x) := by
    rw [map_smul]
    exact (algebraMap_smul ℂ t _).symm
  rw [he]
  apply expUnit_ad_mem_centralizerGroup
  · intro z hz
    exact (LieModule.mem_maxTrivSubmodule ℂ L L z).mp hz _
  · simp

private theorem inner_mem : innerAutomorphismGroup L ≤
    (Subgroup.connectedComponentOfOne H).map (H).subtype := by
  let h := isExpLieAlgebra_of_isClosed H hc
  apply Subgroup.closure_le _ |>.mpr
  rintro u ⟨x, hx⟩
  let X : lieSubmodule H hc := ⟨LieAlgebra.ad ℂ L x, ad_mem x⟩
  refine ⟨h.expG X, ?_, Units.ext ?_⟩
  · rw [← h.closure_range_expG]
    exact Subgroup.subset_closure (mem_range_self X)
  · rw [hx, expAd_eq]
    rfl

private def upper : Subalgebra ℂ E where
  carrier := {t | IsUpper b w t}
  zero_mem' := fun _ => Submodule.zero_mem _
  one_mem' := LinearAlgebra.WeightedBasis.isUpper_one (b := b) (w := w)
  add_mem' := fun ht hu j => Submodule.add_mem _ (ht j) (hu j)
  mul_mem' := fun ht hu => IsUpper.mul ht hu
  algebraMap_mem' := fun c j => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (LinearAlgebra.WeightedBasis.isUpper_one (b := b) (w := w) j)

private def upperGroup : Subgroup Eˣ where
  carrier := {g | IsUpper b w g.val}
  one_mem' := LinearAlgebra.WeightedBasis.isUpper_one (b := b) (w := w)
  mul_mem' := fun ht hu => IsUpper.mul ht hu
  inv_mem' := fun h => IsUpper.inv h

private theorem upper_closed : IsClosed (↑(H ⊓ upperGroup b w) : Set Eˣ) := by
  have h : IsClosed (upper b w : Set E) := (upper b w).toSubmodule.closed_of_finiteDimensional
  exact (hc).inter (h.preimage Units.continuous_val)

private theorem ad_upper (hb : IsGradedBracket b w) {x : L} (hx : x ∈ Fge b w 0) :
    LieAlgebra.ad ℂ L x ∈ lieSubmodule (H ⊓ upperGroup b w) (upper_closed b w) := by
  have ha : LieAlgebra.ad ℂ L x ∈ upper b w := by
    intro j
    change ⁅x, b j⁆ ∈ Fge b w (w j)
    exact lie_mem_of_basis b (p := fun i => 0 ≤ w i) (q := fun i => w j ≤ w i)
      (fun i l hi hl => supp_mono b (fun k hk => by linarith) (hb i l)) hx
      (basis_mem_supp b le_rfl)
  rw [mem_lieSubmodule]
  intro t
  refine ⟨(mem_lieSubmodule hc).mp (ad_mem x) t, ?_⟩
  have h : IsClosed (upper b w : Set E) := (upper b w).toSubmodule.closed_of_finiteDimensional
  change exp (t • LieAlgebra.ad ℂ L x) ∈ upper b w
  rw [← algebraMap_smul ℂ t]
  rw [exp_eq_tsum ℂ]
  exact tsum_mem h fun i => (upper b w).smul_mem (pow_mem ((upper b w).smul_mem ha _) i) _

end General

open private complexDagger_involutive complexTraceForm_lie_left_complex from
  Langlands.Representation.RealReductive.CartanRootMultiplicity

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local notation "L" => R.complexLieAlgebra
local notation "E" => Module.End ℂ L
local notation "H" => centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
local notation "hc" => isClosed_centralizerGroup (LieAlgebra.center ℂ L : Set L) ∅

private theorem lie_inner {D : E} (hD : D ∈ lieSubmodule H hc) :
    ∃ x : L, LieAlgebra.ad ℂ L x = D := by
  obtain ⟨hd,hz,_⟩ := derivation_of_mem_lieSubmodule hD
  obtain ⟨y,z,he⟩ := R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm.exists_eq_ad_of_complex_derivation
    D hd (fun v hv => hz _ (by
      apply (LieModule.mem_maxTrivSubmodule ℂ L L _).mpr
      exact IsPositiveAdjointForm.lie_one_tmul_of_mem_center hv))
  exact ⟨(1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] z, LinearMap.ext (fun v => (he v).symm)⟩

private def tracePair : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  ((R.complexTraceForm.restrictScalars₁₂ ℝ ℝ).compr₂ Complex.reLm).compl₁₂
    LinearMap.id R.complexDagger

private theorem skew_pair {x : L} (hx : R.complexDagger x = -x) (y : L) :
    tracePair R ⁅x, y⁆ y + tracePair R y ⁅x, y⁆ = 0 := by
  change (R.complexTraceForm ⁅x, y⁆ (R.complexDagger y)).re +
    (R.complexTraceForm y (R.complexDagger ⁅x, y⁆)).re = 0
  rw [R.complexDagger_lie, hx, show ⁅R.complexDagger y, -x⁆ = ⁅x, R.complexDagger y⁆ by
      rw [← lie_skew, neg_lie, neg_neg],
    complexTraceForm_lie_left_complex R, Complex.neg_re, neg_add_cancel]

variable {ι : Type w} [Fintype ι]

private def evalBasis (b : Basis ι ℂ R.complexLieAlgebra) (i : ι) : E →ₗ[ℝ] L :=
  { toFun := fun T => T (b i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def form (b : Basis ι ℂ R.complexLieAlgebra) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  ∑ i : ι, (tracePair R).compl₁₂ (evalBasis R b i) (evalBasis R b i)

private theorem form_apply (b : Basis ι ℂ R.complexLieAlgebra) (T U : E) :
    form R b T U = ∑ i : ι, tracePair R (T (b i)) (U (b i)) := by
  simp only [form, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  rfl

private theorem form_pos (b : Basis ι ℂ R.complexLieAlgebra) (T : E) (hT : T ≠ 0) : 0 < form R b T T := by
  rw [form_apply]
  have h (x : L) (hx : x ≠ 0) : 0 < tracePair R x x := R.complexTraceForm_complexDagger_re_pos hx
  have hw : ∃ i, T (b i) ≠ 0 := by
    by_contra! hz
    exact hT (b.ext fun i => hz i)
  obtain ⟨i,hi⟩ := hw
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,h _ hi⟩
  by_cases hj : T (b j) = 0
  · simp [hj]
  exact (h _ hj).le

private theorem form_skew (b : Basis ι ℂ R.complexLieAlgebra) {x : L} (hx : R.complexDagger x = -x) (T : E) :
    form R b (LieAlgebra.ad ℂ L x * T) T + form R b T (LieAlgebra.ad ℂ L x * T) = 0 := by
  rw [form_apply, form_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => skew_pair R hx (T (b i))

private theorem split (b : Basis ι ℂ R.complexLieAlgebra) (w : ι → ℝ)
    {D : E} (hD : D ∈ lieSubmodule H hc) :
    ∃ x ∈ Fgt b (-w) 0, ∃ y ∈ Fge b w 0, LieAlgebra.ad ℂ L (x + y) = D := by
  obtain ⟨z,rfl⟩ := lie_inner R hD
  let p := fun i => 0 < (-w) i
  refine ⟨proj b p z, proj_mem_supp b _ _, proj b (fun i => ¬ p i) z,
    supp_mono b (fun i h => ?_) (proj_mem_supp b _ _), ?_⟩
  · simpa only [p, Pi.neg_apply, not_lt, neg_nonpos] using h
  · have he := LinearMap.congr_fun (proj_add_proj_not b p) z
    rw [LinearMap.add_apply, Module.End.one_apply] at he
    rw [he]

private theorem neg_dagger (x : L) :
    R.complexDagger (x - R.complexDagger x) = -(x - R.complexDagger x) := by
  rw [map_sub, complexDagger_involutive R, neg_sub]

end AdjointFlag

open AdjointFlag
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A compact subgroup and the filtration stabilizer span the Lie algebra of
the automorphisms fixing the center. This gives bounded local representatives
with finitely many constant frames. -/
theorem adjointFlagSections
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : AdjointFlagSectionsStatement.{u,v,w} R := by
  classical
  let L := R.complexLieAlgebra
  let H := centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
  have hH : IsClosed (H : Set (Module.End ℂ L)ˣ) := isClosed_centralizerGroup _ _
  constructor
  · intro g hg
    obtain ⟨y,_,rfl⟩ := inner_mem hg
    exact y.property
  intro ι _ b w hb hw
  let P := H ⊓ upperGroup b w
  have hP : IsClosed (P : Set (Module.End ℂ L)ˣ) := upper_closed b w
  let W := ((Fgt b (-w) 0).restrictScalars ℝ).map
    ((LieAlgebra.ad ℂ L).toLinearMap.restrictScalars ℝ)
  have hW : W ≤ lieSubmodule H hH := by
    rintro D ⟨x, _, rfl⟩
    exact ad_mem x
  have hsup : lieSubmodule H hH ≤ W ⊔ lieSubmodule P hP := by
    intro D hD
    obtain ⟨x,hx,y,hy,he⟩ := AdjointFlag.split R b w hD
    rw [map_add] at he
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, hx, rfl⟩, _, ad_upper b w hb hy, he⟩
  obtain ⟨K,hK,hle,_,hk⟩ := compactSkewSubgroup H hH (form R b) (form_pos R b)
  have hspan : lieSubmodule H hH ≤ lieSubmodule K hK.isClosed ⊔ lieSubmodule P hP := by
    intro D hD
    obtain ⟨x,hx,y,hy,he⟩ := AdjointFlag.split R b w hD
    refine Submodule.mem_sup.mpr ⟨LieAlgebra.ad ℂ L (x - R.complexDagger x),
      (hk _).mpr ⟨ad_mem _, form_skew R b (neg_dagger R x)⟩,
      LieAlgebra.ad ℂ L (R.complexDagger x + y),
      ad_upper b w hb ((Fge b w 0).add_mem (hw x hx) hy), ?_⟩
    rw [← map_add, ← add_assoc, sub_add_cancel, he]
  obtain ⟨s,S,hS,h⟩ := compactFlagSections H K P hH hK hP hle inf_le_left hspan W hW hsup
  let f : K → H := fun k => ⟨k.val, hle k.property⟩
  refine ⟨s.image f, S, hS, fun g hg => ?_⟩
  have hconn : g ∈ Subgroup.connectedComponentOfOne H := by
    obtain ⟨y,hy,he⟩ := inner_mem hg
    exact (show y = g from Subtype.ext he) ▸ hy
  obtain ⟨k,hks,α,ha,haS,hf⟩ := h g hconn
  refine ⟨f k, Finset.mem_image_of_mem f hks, α, ha, haS, ?_⟩
  filter_upwards [hf] with y hy
  obtain ⟨⟨x,hx,hxe⟩,p,hp,he⟩ := hy
  exact ⟨⟨x,hx,hxe⟩,⟨p,hp.1⟩,hp.2,he⟩

end Langlands.RealReductive
