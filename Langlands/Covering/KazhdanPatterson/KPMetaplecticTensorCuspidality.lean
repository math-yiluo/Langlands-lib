import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-! # Cuspidality of metaplectic tensors of quasicuspidal blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (Triple)

attribute [local instance] trivialCoefficientAction

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
  (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (S : BlockRefinement B)

local notation "σᵢ" => twistedBlockCocycle B κ H c
local notation "Uᵢ" i =>
  (@Triple.U _ _ (LocalSplitData.topology (Dᵢ i)) (kpParabolicTriple (σᵢ i) (Dᵢ i) hn (S i)))

/-- The canonically lifted radical of a refined block lies in the block's determinant-power
preimage. -/
def kpRefinedBlockPowerInclusion (i : Fin B.length) :
    (Uᵢ i) →* powerFactorPreimage B n κ H c i :=
  Subgroup.inclusion (by
    intro x hx
    obtain ⟨z, rfl⟩ := hx
    change ↥((S i).unipotentSubgroup F) at z
    let s := (blockUnipotentSplitting (S i) n hn (projection (σᵢ i))
      (projection_surjective (σᵢ i)) (σᵢ i).ker_projection_le_center
      ((σᵢ i).ker_projection_pow n (fun a => Subtype.ext a.property))).default
    change ∃ a : Fˣ, a ^ n = GeneralLinear.determinant (projection (σᵢ i) (s.val z))
    exact ⟨1, by rw [one_pow, s.property,
      (S i).determinant_eq_one_of_mem_unipotentSubgroup z.property]⟩)

/-- Under the supplied Levi comparison the canonical block lift belongs to the relative
lifted radical. -/
theorem coveredLeviBlockInclusion_mem_refinedRadical (i : Fin B.length) (x : Uᵢ i) :
    coveredLeviBlockInclusion B σ κ H c m i x.val ∈ kpLeviRefinedRadical σ D hn B S := by
  obtain ⟨x, ⟨u, rfl⟩⟩ := x
  let s := (blockUnipotentSplitting (S i) n hn (projection (σᵢ i))
    (projection_surjective (σᵢ i)) (σᵢ i).ker_projection_le_center
    ((σᵢ i).ker_projection_pow n (fun a => Subtype.ext a.property))).default
  let t := (blockUnipotentSplitting (B.flatten S) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  have hblock (v : (S i).unipotentSubgroup F) :
      leviBlockInclusion B i v.val ∈ Geometric.refinedUnipotent F B S := by
    rw [Geometric.mem_refinedUnipotent]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
        using v.property
    · simpa only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
        using (Subgroup.one_mem ((S j).unipotentSubgroup F))
  let A : (S i).unipotentSubgroup F →* (B.flatten S).unipotentSubgroup F :=
    ((B.leviEmbedding F).comp ((leviBlockInclusion B i).comp ((S i).unipotentSubgroup F).subtype)).codRestrict _
      (fun v => by
        change B.leviEmbedding F (leviBlockInclusion B i v.val) ∈ (B.flatten S).unipotentSubgroup F
        rw [← Parabolic.flattenedUnipotentComparison F r B S]
        exact (Parabolic.preimageSection F B (Geometric.refinedUnipotent F B S) ⟨_, hblock v⟩).property)
  let f := (leviPreimage B σ).subtype.comp (coveredLeviBlockInclusion B σ κ H c m i)
  have heq : f (s.val u) = t.val (A u) := by
    obtain ⟨v, rfl⟩ := ((S i).unipotentSubgroupPowerEquiv n hn).surjective u
    change f (s.val (v ^ n)) = t.val (A (v ^ n))
    rw [map_pow, map_pow, map_pow, map_pow]
    apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
    rw [t.property]
    change B.leviEmbedding F (leviBlockInclusion B i (projection (σᵢ i) (s.val v))) = _
    rw [s.property]
    rfl
  exact ⟨A u, heq.symm⟩

private theorem coinvariants_subsingleton_of_orbit {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (N : Subgroup G)
    (hρ : ρ.IsIrreducible) (v : V) (hv : v ≠ 0)
    (h : ∀ g, Jacquet.mk ρ N (ρ g v) = 0) : Subsingleton (Jacquet.Coinvariants ρ N) := by
  let C : G → Submodule ℂ V := fun g => LinearMap.ker (Jacquet.mk ρ N ∘ₗ ρ g)
  let S : Subrepresentation ρ :=
    { toSubmodule := ⨅ g, C g
      apply_mem_toSubmodule := by
        intro g x hx
        apply (Submodule.mem_iInf C).mpr
        intro b
        change Jacquet.mk ρ N (ρ b (ρ g x)) = 0
        rw [← Module.End.mul_apply, ← map_mul]
        exact (Submodule.mem_iInf C).mp hx (b * g) }
  have hvS : v ∈ S := (Submodule.mem_iInf C).mpr h
  have hS : S ≠ ⊥ := by
    intro he
    rw [he] at hvS
    exact hv hvS
  have := hρ
  have htop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hS
  apply (FiniteTensor.subsingleton_coinvariants_iff ρ N).mpr
  intro x
  have hx : x ∈ S := htop.ge (by trivial)
  have h1 : Jacquet.mk ρ N (ρ 1 x) = 0 := (Submodule.mem_iInf C).mp hx 1
  exact (Jacquet.mk_eq_zero ρ N x).mp (by simpa only [map_one, Module.End.one_apply] using h1)

private theorem coinvariants_subsingleton_of_tensor_orbit
    {G H L ι : Type*} [Group G] [Group H] [Group L] [DecidableEq ι]
    {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (inclusion : H →* G) (tensor : Representation ℂ H (PiTensorProduct ℂ W))
    (target : Representation ℂ G Y) (N : Subgroup G) (i : ι)
    (block : Representation ℂ L (W i)) (U : Subgroup L)
    (hTarget : target.IsIrreducible) (hBlock : Subsingleton (Jacquet.Coinvariants block U))
    (f : PiTensorProduct ℂ W →ₗ[ℂ] Y)
    (hf : ∀ x v, f (tensor x v) = target (inclusion x) (f v))
    (z : PiTensorProduct ℂ W) (hz : f z ≠ 0)
    (hConj : ∀ g : G, ∃ b : L, ∀ u : U, ∃ x : H, ∃ v : N,
      tensor x = PiTensorProduct.map (FiniteTensor.slot i (block (b * u.val * b⁻¹))) ∧
        g * inclusion x = v.val * g) :
    Subsingleton (Jacquet.Coinvariants target N) := by
  have := hBlock
  apply coinvariants_subsingleton_of_orbit target N hTarget (f z) hz
  intro g
  let eval : PiTensorProduct ℂ W →ₗ[ℂ] Jacquet.Coinvariants target N :=
    Jacquet.mk target N ∘ₗ target g ∘ₗ f
  change eval z = 0
  suffices h : eval = 0 by rw [h, LinearMap.zero_apply]
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  change eval (PiTensorProduct.tprod ℂ a) = 0
  obtain ⟨b, hb⟩ := hConj g
  let t := (PiTensorProduct.tprod ℂ).toLinearMap a i
  let q := eval ∘ₗ t ∘ₗ block b
  have hq : ∀ u : U, q ∘ₗ block u.val = q := by
    intro u
    obtain ⟨x, v, hx, hmove⟩ := hb u
    have ht (w : W i) : tensor x (t (block b w)) = t (block b (block u.val w)) := by
      rw [hx]
      change PiTensorProduct.map (FiniteTensor.slot i (block (b * u.val * b⁻¹)))
        (PiTensorProduct.tprod ℂ (Function.update a i (block b w))) = _
      rw [FiniteTensor.map_slot_tprod_update]
      change t (block (b * u.val * b⁻¹) (block b w)) = _
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
    ext w
    change Jacquet.mk target N (target g (f (t (block b (block u.val w))))) =
      Jacquet.mk target N (target g (f (t (block b w))))
    rw [← ht w, hf x, ← Module.End.mul_apply, ← map_mul, hmove, map_mul, Module.End.mul_apply]
    exact Jacquet.mk_apply_subgroup target N v _
  have hzero : q (block b⁻¹ (a i)) = 0 := by
    rw [← Jacquet.lift_mk block U q hq, Subsingleton.elim (Jacquet.mk block U _) 0, map_zero]
  change eval (t (block b (block b⁻¹ (a i)))) = 0 at hzero
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    t, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using hzero

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hexp : ∀ a : rootsOfUnity n F, a ^ n = 1) (hB : 0 < B.length)
  (factors : ∀ i : Fin B.length,
    KPGenuineSmoothRep.{uV, u} (twistedBlockCocycle B κ H c i) (Dᵢ i).topology ε)
  (ω : Subgroup.center σ.Extension →* ℂˣ)
  (τ : KPGenuineLeviSmoothRep.{uV, u} σ D.topology ε B)

set_option maxHeartbeats 1500000 in
/-- A metaplectic tensor of quasicuspidal block representations is quasicuspidal on the
covered Levi. -/
theorem kpMetaplecticTensor_quasicuspidal
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hexp Dᵢ hB factors ω τ)
    (hFactors : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      IsKPQuasicuspidal (σᵢ i) (Dᵢ i) hn (factors i).obj.representation) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsKPLeviQuasicuspidal σ D hn B τ.obj.representation := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
    fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
  intro Q hQ
  obtain ⟨i, hi⟩ := CuspidalSupport.exists_parabolic_ne_top Q hQ
  obtain ⟨hirr, _, f, z, hz⟩ := hτ
  let blocks := fun j => (blockPowerRestriction B n ε κ H c Dᵢ j).obj (factors j)
  let W : Fin B.length → Type uV := fun j => (blocks j).obj
  let T := (coveredLeviPowerTensor B n σ hn D ε κ H c m hexp Dᵢ hB blocks).obj
  let N := kpLeviRefinedRadical σ D hn B Q
  let U := @Triple.U _ _ (Dᵢ i).topology (kpParabolicTriple (σᵢ i) (Dᵢ i) hn (Q i))
  let tensor : Representation ℂ (coveredLeviPowerSubgroup B n σ) (PiTensorProduct ℂ W) :=
    T.representation
  let block : Representation ℂ (σᵢ i).Extension (W i) := (factors i).obj.representation
  refine coinvariants_subsingleton_of_tensor_orbit (coveredLeviPowerSubgroup B n σ).subtype
    tensor τ.obj.representation N i block U hirr (hFactors i (Q i) hi)
    (SmoothRep.hom f).toLinearMap (fun x v => (SmoothRep.hom f).isIntertwining _ _ x v) z hz ?_
  intro g
  obtain ⟨b, _, hconj⟩ := exists_conjugate_coveredLeviBlockInclusion B σ κ H c m n hexp i g⁻¹
  refine ⟨b, fun u => ?_⟩
  let I := coveredLeviBlockInclusion B σ κ H c m i
  let x := kpRefinedBlockPowerInclusion hn B κ H c Dᵢ Q i u
  let x' : powerFactorPreimage B n κ H c i := ⟨b * x.val * b⁻¹, by
    have hnormal : (powerFactorPreimage B n κ H c i).Normal :=
      inferInstanceAs (((determinantPowerSubgroup n (B.size i) F).comap (projection (σᵢ i))).Normal)
    exact hnormal.conj_mem _ x.property b⟩
  let p := localAmbientPowerPresentation B n κ H c σ m hexp hB
  let y := coveredLeviPowerEquiv B n σ (p.projection (Pi.mulSingle i x'))
  refine ⟨y, ⟨I u.val, coveredLeviBlockInclusion_mem_refinedRadical hn B σ D κ H c m Dᵢ Q i u⟩, ?_, ?_⟩
  · calc
      tensor y = FiniteTensor.external (fun j => (blocks j).obj.representation) (Pi.mulSingle i x') :=
        coveredLeviPowerTensor_projection B n σ hn D ε κ H c m hexp Dᵢ hB blocks (Pi.mulSingle i x')
      _ = PiTensorProduct.map (FiniteTensor.slot i ((blocks i).obj.representation x')) :=
        FiniteTensor.external_mulSingle (fun j => (blocks j).obj.representation) i x'
      _ = _ := rfl
  · change g * y.val = I u.val * g
    rw [coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m n hexp hB i x']
    change g * I x'.val = I x.val * g
    calc
      g * I x'.val = g * (I x'.val * g⁻¹) * g := by group
      _ = g * (g⁻¹ * I x.val) * g := by rw [hconj x]
      _ = I x.val * g := by simp

end Langlands.KazhdanPatterson
