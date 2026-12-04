import Langlands.Covering.KazhdanPatterson.KPShapeLeviTransport
import Langlands.Covering.KazhdanPatterson.KPSegmentGeometricScalars
import Langlands.Covering.KazhdanPatterson.KPSegmentWordSeparation
import Langlands.Covering.KazhdanPatterson.KPUniformTensorPermutation
import Langlands.Covering.KazhdanPatterson.KPUniformWords
import Langlands.Covering.KazhdanPatterson.KPAdjacentCentralScalar
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues

/-! # Block scalars on the words of a segment tensor in the root-subset Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- A weighted product of central elements commutes with an ambient element commuting with
every factor of positive weight. -/
theorem centralWordTest_commute {X : Type*} [Group X] {M : Subgroup X} {m : ℕ}
    (zC : Fin m → Subgroup.center M) (w : Fin m → ℕ) (g : X)
    (h : ∀ i, w i ≠ 0 → Commute g ((zC i : M) : X)) :
    Commute g ((centralWordTest zC w : M) : X) := by
  let φ : Subgroup.center M →* X := M.subtype.comp (Subgroup.center M).subtype
  change Commute g (φ (centralWordTest zC w))
  unfold centralWordTest
  rw [map_list_prod]
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  rw [map_pow]
  by_cases hw : w i = 0
  · rw [hw, pow_zero]
    exact Commute.one_right g
  · exact (h i hw).pow_right _

section Singleton

variable {F : Type u} [Field F] {A : Type u} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))

/-- A lifted block scalar power in a singleton block of an adjacent merge commutes with every
element of the cover lying over the merged Levi. -/
theorem coveredLeviBlockScalarPower_commute_adjacentMerge (e : ℕ) (hexp : ∀ z : A, z ^ e = 1)
    (k : ℕ) (hk : k + 1 < B.length) (i : Fin B.length) (hi₁ : i.val ≠ k) (hi₂ : i.val ≠ k + 1)
    (a : Fˣ) (g : σ.Extension)
    (hg : projection σ g ∈ (B.adjacentMerge k hk).leviSubgroup F) :
    g * (coveredLeviBlockScalarPower B σ κ H c m e i a).val =
      (coveredLeviBlockScalarPower B σ κ H c m e i a).val * g := by
  classical
  let C := B.adjacentMerge k hk
  have hL : B.leviEmbedding F (leviBlockInclusion B i (GeneralLinear.scalar a)) =
      C.blockScalar F (Pi.mulSingle (B.adjacentCollapse k hk i) a) := by
    rw [← blockScalar_mulSingle_eq_of_adjacentSingleton B k hk i hi₁ hi₂ a]
    change _ = B.leviEmbedding F (B.blockScalarLevi F (Pi.mulSingle i a))
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [leviBlockInclusion]
    · simp [leviBlockInclusion, Pi.mulSingle_eq_of_ne hj]
  have h := coveredLeviBlockScalarPower_conj B σ κ H c m e hexp g i i a (by
    obtain ⟨l, hl⟩ := hg
    rw [hL, ← hl]
    change C.leviEmbedding F l * C.leviEmbedding F (C.blockScalarLevi F _) *
      (C.leviEmbedding F l)⁻¹ = C.leviEmbedding F (C.blockScalarLevi F _)
    rw [← map_mul, ← map_inv, ← map_mul, ← C.blockScalarLevi_commute F _ l, mul_assoc,
      mul_inv_cancel, mul_one])
  exact mul_inv_eq_iff_eq_mul.mp h

end Singleton

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "Iₛ" => BlockShape.leviRootSubsetEquiv Δ.degree Δ.shape
local notation "eₛ" => kpShapeLeviEquiv (G Δ.degree) (D Δ.degree) Iₛ
  (kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape)

set_option maxHeartbeats 2000000 in
/-- On the block-permutation word `e` of a segment tensor, transported to the root-subset Levi,
the block scalar power in block `i` acts by the scalar of the member `e i`. -/
theorem KPSegment.uniformWord_blockScalarPower_action
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ)
    (a : Fˣ) (α : ℂ) (β : ℝ)
    (hmember : letI := (D Δ.rank).topology; ∀ (j : ℕ) (v : (Δ.member j).obj),
      (Δ.member j).obj.representation (coverScalarPower (G Δ.rank) n a) v =
        (α * (β : ℂ) ^ j) • v)
    (e : Equiv.Perm (Fin Δ.length)) (i : Fin Δ.length)
    (v : letI := (D Δ.degree).topology; τ.obj) :
    letI := (D Δ.degree).topology
    (kpUniformWord Δ.rank_pos (G Δ.degree) (D Δ.degree) (SmoothRep.pullback eₛ τ.obj) e).representation
      ((eₛ).symm (coveredLeviBlockScalarPower Δ.shape (G Δ.degree) (fun i => K (Δ.shape.size i)) H c
        m n i a)) v = (α * (β : ℂ) ^ (e i).val) • v := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup (G Δ.degree).Extension := (D Δ.degree).isTopologicalGroup
  let g := kpUniformPermutationLift Δ.rank_pos (G Δ.degree) e
  have h₂ := kpUniformPermutationLift_normalizes Δ.rank_pos (G Δ.degree) e
  have hprod := IsGenuineMetaplecticTensorProduct.uniform_permutation Δ.rank_pos (G Δ.degree)
    (D Δ.degree) hn ε (K Δ.rank) H c m hA Δ.length_pos (D Δ.rank) Δ.factors ω τ hτ e g
    (projection_kpUniformPermutationLift Δ.rank_pos (G Δ.degree) e) h₂
  have hact := hprod.blockScalarPower_action Δ.shape n _ hn (D Δ.degree) ε
    (fun _ => K Δ.rank) H c m hA (fun _ => D Δ.rank) Δ.length_pos i a
    (α * (β : ℂ) ^ (e i).val) (hmember (e i).val)
  change ((conjugationFunctor g (kpUniformPermutationLift_normalizes_standard Δ.rank_pos
    (G Δ.degree) e)).obj (SmoothRep.pullback eₛ τ.obj)).representation _ v = _
  rw [conjugation_pullback_kpShapeLeviEquiv_apply (G Δ.degree) (D Δ.degree) Iₛ
    (kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape) τ.obj g _ h₂,
    ContinuousMulEquiv.apply_symm_apply]
  exact hact v


include hA in
/-- The lifted block scalar power, transported to the root-subset Levi, is central there. -/
theorem KPSegment.blockScalarStandard_mem_center
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (a : Fˣ) (i : Fin Δ.length) :
    letI := (D Δ.degree).topology
    (eₛ).symm (coveredLeviBlockScalarPower Δ.shape (G Δ.degree) (fun i => K (Δ.shape.size i)) H c
      m n i a) ∈ Subgroup.center (kpStandardLevi (G Δ.degree) Iₛ) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  rw [Subgroup.mem_center_iff]
  intro g
  apply (eₛ).injective
  rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
  exact Subgroup.mem_center_iff.mp (coveredLeviBlockScalarPower_mem_center Δ.shape (G Δ.degree)
    (fun i => K (Δ.shape.size i)) H c m n hA i a) (eₛ g)

include hA in
/-- In a singleton block of an adjacent merge, the transported block scalar power commutes with
the merged root-subset Levi. -/
theorem KPSegment.blockScalarStandard_commute
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (a : Fˣ) (k : ℕ) (hk : k + 1 < Δ.length) (i : Fin Δ.length) (hi₁ : i.val ≠ k)
    (hi₂ : i.val ≠ k + 1)
    (g : kpStandardLevi (G Δ.degree)
      (BlockShape.leviRootSubsetEquiv Δ.degree (BlockShape.adjacentMerge Δ.shape k hk))) :
    letI := (D Δ.degree).topology
    Commute (g : (G Δ.degree).Extension)
      (((eₛ).symm (coveredLeviBlockScalarPower Δ.shape (G Δ.degree) (fun i => K (Δ.shape.size i))
        H c m n i a) : kpStandardLevi (G Δ.degree) Iₛ) : (G Δ.degree).Extension) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  have hg := g.property
  rw [mem_kpStandardLevi, kpRootShape_leviRootSubsetEquiv] at hg
  rw [kpShapeLeviEquiv_symm_coe]
  exact coveredLeviBlockScalarPower_commute_adjacentMerge Δ.shape (G Δ.degree)
    (fun i => K (Δ.shape.size i)) H c m n hA k hk i hi₁ hi₂ a g hg

set_option maxHeartbeats 4000000 in
/-- Central block scalar powers in the uniform root-subset Levi acting on each word by geometric
scalars of the corresponding members. -/
theorem KPSegment.exists_blockScalarStandard [NeZero n]
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ) :
    letI := (D Δ.degree).topology
    ∃ (α : ℂ) (β : ℝ) (zC : Fin Δ.length → Subgroup.center (kpStandardLevi (G Δ.degree) Iₛ)),
      α ≠ 0 ∧ 0 < β ∧ β < 1 ∧
      (∀ e (i : Fin Δ.length) v, (kpUniformWord Δ.rank_pos (G Δ.degree) (D Δ.degree)
        (SmoothRep.pullback eₛ τ.obj) e).representation ((zC i : kpStandardLevi (G Δ.degree) Iₛ)) v =
          (α * (β : ℂ) ^ (e i).val) • v) ∧
      (∀ k (hk : k + 1 < Δ.length) (i : Fin Δ.length), i.val ≠ k → i.val ≠ k + 1 →
        ∀ g : kpStandardLevi (G Δ.degree)
          (BlockShape.leviRootSubsetEquiv Δ.degree (BlockShape.adjacentMerge Δ.shape k hk)),
        Commute (g : (G Δ.degree).Extension)
          (((zC i : kpStandardLevi (G Δ.degree) Iₛ)) : (G Δ.degree).Extension)) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  obtain ⟨α, β, hα, hβ₀, hβ₁, hmember⟩ :=
    Δ.exists_geometric_scalarPower_eigenvalues n hn0 hA a ha hstep hbase
  refine ⟨α, β, fun i => ⟨_, Δ.blockScalarStandard_mem_center hA K H c D ε m a i⟩, hα, hβ₀, hβ₁,
    fun e i v => Δ.uniformWord_blockScalarPower_action hn hA K H c D ε m ω τ hτ a α β hmember e i v,
    fun k hk i hi₁ hi₂ g => Δ.blockScalarStandard_commute hA K H c D ε m a k hk i hi₁ hi₂ g⟩

end Langlands.KazhdanPatterson
