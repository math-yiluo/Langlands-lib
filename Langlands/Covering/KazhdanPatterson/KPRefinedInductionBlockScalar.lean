import Langlands.Covering.KazhdanPatterson.KPRefinedInductionEndCount
import Langlands.Covering.KazhdanPatterson.KPUniformBlockScalarRegularity
import Langlands.Representation.Classification.InductionWeakJacquetBoundsSpectral

/-! # Block scalar powers on relative normalized induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction Langlands.Group.Center.centerCommGroup

variable {F : Type u} [Field F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mFine : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun j => K ((B.flatten S).size j)) H c)
    σ (MonoidHom.id _) ((B.flatten S).leviEmbedding F))

/-- Multiply the lifted scalar powers in all fine blocks of one coarse block. -/
def coveredRefinedBlockScalarProduct (i : Fin B.length) (a : Fˣ) :
    Subgroup.center (leviPreimage (B.flatten S) σ) :=
  ∏ j : Fin (S i).length,
    ⟨coveredLeviBlockScalarPower (B.flatten S) σ (fun k => K ((B.flatten S).size k))
      H c mFine n (B.flattenBlockEquiv S ⟨i, j⟩) a,
      coveredLeviBlockScalarPower_mem_center (B.flatten S) σ (fun k => K ((B.flatten S).size k))
        H c mFine n rootsOfUnity_pow_self (B.flattenBlockEquiv S ⟨i, j⟩) a⟩

/-- Its projection is the power of the coarse block scalar. -/
theorem projection_coveredRefinedBlockScalarProduct (i : Fin B.length) (a : Fˣ) :
    projection σ (coveredRefinedBlockScalarProduct B S σ K H c mFine i a).val.val =
      B.leviEmbedding F (leviBlockInclusion B i (scalar (a ^ n))) := by
  let t (j : Fin (S i).length) : Subgroup.center (leviPreimage (B.flatten S) σ) :=
    ⟨coveredLeviBlockScalarPower (B.flatten S) σ (fun k => K ((B.flatten S).size k))
      H c mFine n (B.flattenBlockEquiv S ⟨i, j⟩) a,
      coveredLeviBlockScalarPower_mem_center (B.flatten S) σ (fun k => K ((B.flatten S).size k))
        H c mFine n rootsOfUnity_pow_self (B.flattenBlockEquiv S ⟨i, j⟩) a⟩
  let φ : Subgroup.center (leviPreimage (B.flatten S) σ) →* GeneralLinear r F :=
    (projection σ).comp ((leviPreimage (B.flatten S) σ).subtype.comp (Subgroup.center _).subtype)
  let ψ : (Fin (S i).length → Fˣ) →* GeneralLinear r F :=
    (B.leviEmbedding F).comp ((leviBlockInclusion B i).comp ((S i).blockScalar F))
  have hsingle (j : Fin (S i).length) : φ (t j) = ψ (Pi.mulSingle j (a ^ n)) := by
    change projection σ (t j).val.val = _
    rw [show (t j).val = coveredLeviBlockScalarPower (B.flatten S) σ
      (fun k => K ((B.flatten S).size k)) H c mFine n (B.flattenBlockEquiv S ⟨i, j⟩) a from rfl,
      projection_coveredLeviBlockScalarPower, ← flatten_leviEmbedding_blockScalar]
    change (B.leviEmbedding F) (leviBlockInclusion B i ((S i).leviEmbedding F _)) =
      (B.leviEmbedding F) (leviBlockInclusion B i
        ((S i).leviEmbedding F ((S i).blockScalarLevi F (Pi.mulSingle j (a ^ n)))))
    apply congrArg (fun m => B.leviEmbedding F (leviBlockInclusion B i ((S i).leviEmbedding F m)))
    funext k
    by_cases h : k = j
    · subst k
      simp [leviBlockInclusion]
    · simp [leviBlockInclusion, Pi.mulSingle_eq_of_ne h]
  have hprod (J : Finset (Fin (S i).length)) :
      φ (∏ j ∈ J, t j) = ψ (∏ j ∈ J, Pi.mulSingle j (a ^ n)) := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih => simp only [Finset.prod_insert hj, map_mul, hsingle, ih]
  change φ (∏ j, t j) = _
  rw [hprod Finset.univ, Finset.univ_prod_mulSingle]
  change B.leviEmbedding F (leviBlockInclusion B i
    ((S i).leviEmbedding F ((S i).blockScalarLevi F fun _ => a ^ n))) = _
  rw [Geometric.leviEmbedding_blockScalarLevi_const]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (mCoarse : NormalizedTwoCocycle.MapData
    (blockLeviCocycle B (fun j => K (B.size j)) H c)
    σ (MonoidHom.id _) (B.leviEmbedding F))

set_option maxHeartbeats 1500000 in
/-- The coarse block scalar acts on the relative induction by a scalar
whose modulus is the product of the moduli on its fine blocks. -/
theorem refinedCoveredInduction_blockScalarPower_action
    (W : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (B.flatten S))
    (i : Fin B.length) (a : Fˣ) (z : Fin (S i).length → ℂ)
    (hz : letI := D.topology
      ∀ (j : Fin (S i).length) (v : W.obj),
        W.obj.representation (coveredLeviBlockScalarPower (B.flatten S) σ
          (fun k => K ((B.flatten S).size k)) H c mFine n (B.flattenBlockEquiv S ⟨i, j⟩) a) v =
          z j • v) :
    letI := D.topology
    ∃ γ : ℂ, ‖γ‖ = ∏ j, ‖z j‖ ∧
      ∀ v : (refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj W.obj,
        ((refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj W.obj).representation
          (coveredLeviBlockScalarPower B σ (fun k => K (B.size k)) H c mCoarse n i a) v =
          γ • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (leviPreimage B σ) := coveredLeviLocallyCompactSpace B σ D
  let t (j : Fin (S i).length) : Subgroup.center (leviPreimage (B.flatten S) σ) :=
    ⟨_, coveredLeviBlockScalarPower_mem_center (B.flatten S) σ
      (fun k => K ((B.flatten S).size k)) H c mFine n rootsOfUnity_pow_self
      (B.flattenBlockEquiv S ⟨i, j⟩) a⟩
  let p := coveredRefinedBlockScalarProduct B S σ K H c mFine i a
  let q := coveredLeviBlockScalarPower B σ (fun k => K (B.size k)) H c mCoarse n i a
  have hproj : projection σ q.val = projection σ p.val.val :=
    (projection_coveredLeviBlockScalarPower B σ _ H c mCoarse n i a).trans
      (projection_coveredRefinedBlockScalarProduct B S σ K H c mFine i a).symm
  have hker : q.val * p.val.val⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hproj, mul_inv_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hker
  obtain ⟨b, hb⟩ := hker
  have heq : q.val = inl σ b * p.val.val := by rw [hb, inv_mul_cancel_right]
  have hmem : q.val ∈ leviPreimage (B.flatten S) σ := by
    change projection σ q.val ∈ (B.flatten S).leviSubgroup F
    rw [hproj]
    exact p.val.property
  let qFine : leviPreimage (B.flatten S) σ := ⟨q.val, hmem⟩
  have hqFine : qFine = leviCoefficientInclusion σ (B.flatten S) b * p.val :=
    Subtype.ext heq
  have hact (J : Finset (Fin (S i).length)) (v : W.obj) :
      W.obj.representation (∏ j ∈ J, t j).val v = (∏ j ∈ J, z j) • v := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Subgroup.coe_mul, map_mul,
        Module.End.mul_apply, ih, map_smul, hz j, smul_smul, mul_comm]
  let γ : ℂ := (ε.val b : ℂ) * ∏ j, z j
  have hε : ‖(ε.val b : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (fun h => hn (by rw [h, Nat.cast_zero]))
    rw [← Units.val_pow_eq_pow_val, ← map_pow, rootsOfUnity_pow_self, map_one, Units.val_one]
  have hqAct (w : W.obj) : W.obj.representation qFine w = γ • w := by
    rw [hqFine, map_mul, Module.End.mul_apply,
      show W.obj.representation p.val w = (∏ j, z j) • w from hact Finset.univ w,
      map_smul, W.coefficient_action, smul_smul, mul_comm]
  refine ⟨γ, ?_, ?_⟩
  · rw [norm_mul, hε, one_mul, norm_prod]
  · intro v
    let q' : (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ) := ⟨q, hmem⟩
    have hq' : (q' : leviPreimage B σ) ∈ Subgroup.center (leviPreimage B σ) :=
      coveredLeviBlockScalarPower_mem_center B σ _ H c mCoarse n rootsOfUnity_pow_self i a
    exact Aubert.General.normalizedInductionFunctor_apply_of_mem_center
      (refinedCoveredDecomposition B S σ D hn) _ _ q' hq' γ (fun w => hqAct w) v

end Langlands.KazhdanPatterson
