import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Representation.Unitary.SquareIntegrableProof

/-! # Central compatibility under smooth duality and real twists -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u uA v

section ScalarAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z N : Subgroup G} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ N V} {π : Representation ℂ N W}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Scalar compatibility on a subgroup intersection is invariant under equivalence. -/
theorem CentralCharacterCompatible.of_equiv {ω : Z →* ℂˣ}
    (h : CentralCharacterCompatible Z N ω ρ) (E : ρ.Equiv π) :
    CentralCharacterCompatible Z N ω π := by
  intro z hz w
  obtain ⟨v, rfl⟩ := E.surjective w
  let x : N := ⟨z.val, hz⟩
  calc
    π x (E v) = E (ρ x v) := (E.toIntertwiningMap.isIntertwining ρ π x v).symm
    _ = E ((ω z : ℂ) • v) := congrArg E (h z hz v)
    _ = (ω z : ℂ) • E v := E.toLinearEquiv.map_smul _ _

private theorem compatible_contragredient_iff
    (hN : CompactOpenCofinal N) (hs : IsSmooth ρ) (ω : Z →* ℂˣ) :
    CentralCharacterCompatible Z N ω⁻¹ (smoothContragredient ρ) ↔
      CentralCharacterCompatible Z N ω ρ := by
  constructor
  · intro h z hz v
    by_contra hv
    let x : N := ⟨z.val, hz⟩
    have hne : ρ x v - (ω z : ℂ) • v ≠ 0 := sub_ne_zero.mpr hv
    obtain ⟨ℓ, hℓ⟩ := exists_smoothDual_apply_ne_zero_of_compact_cofinal hN ρ hs hne
    have he := congrArg (fun ℓ' : SmoothDual ρ => ℓ'.val v) (h z⁻¹ (N.inv_mem hz) ℓ)
    let y : N := ⟨z.val⁻¹, N.inv_mem hz⟩
    change ℓ.val (ρ y⁻¹ v) = (ω⁻¹ z⁻¹ : ℂ) • ℓ.val v at he
    have hy : y⁻¹ = x := Subtype.ext (inv_inv _)
    rw [hy, MonoidHom.inv_apply, map_inv, inv_inv] at he
    exact hℓ (by rw [map_sub, map_smul, he, sub_self])
  · intro h z hz ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ℓ.val (ρ (⟨z.val, hz⟩ : N)⁻¹ v) = (ω⁻¹ z : ℂ) • ℓ.val v
    have h' : ρ (⟨z.val, hz⟩ : N)⁻¹ v = (ω z⁻¹ : ℂ) • v := h z⁻¹ (N.inv_mem hz) v
    rw [h', map_smul, map_inv, MonoidHom.inv_apply]

end ScalarAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

local notation "σᵢ" => twistedBlockCocycle B κ H c
local notation "Z" => coveredLeviAmbientCenter B σ
local notation "N" => coveredLeviPowerSubgroup B e σ
local notation "Tensor" "(" χ "," π ")" => coveredLeviBlockPowerTensor B e σ he D χ κ H c m hexp Dᵢ hB π
set_option quotPrecheck false in
local notation "Comp" "(" χ "," π "," ω ")" => CentralCharacterCompatible Z N (coveredLeviCenterCharacter B σ ω)
  (Tensor(χ, π)).obj.representation

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted block tensor and the tensor of smooth duals have inverse
prescribed scalar actions on the intersection with the ambient centre. -/
theorem coveredLeviBlockPowerTensor_contragredient_compatible_iff
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε)
    (ha : ∀ i : Fin B.length, letI := (Dᵢ i).topology; (π i).obj.IsAdmissible)
    (ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI := D.topology
    Comp(ε.inverse, kpBlockContragredient B ε κ H c Dᵢ π, ω⁻¹) ↔ Comp(ε, π, ω) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : LocallyCompactSpace (leviPreimage B σ) :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
  have hN : CompactOpenCofinal (N) :=
    Aubert.General.compactOpenCofinal_of_isClosed (coveredLeviPowerOpenSubgroup B e σ he D).isClosed
  let A := (Tensor(ε, π)).obj
  let E := SmoothRep.equivOfIso (coveredLeviBlockPowerTensorContragredientIso B e σ he D ε
    κ H c m hexp Dᵢ hB π ha)
  have hχ : coveredLeviCenterCharacter B σ ω⁻¹ = (coveredLeviCenterCharacter B σ ω)⁻¹ := rfl
  rw [show Comp(ε.inverse, kpBlockContragredient B ε κ H c Dᵢ π, ω⁻¹) =
      CentralCharacterCompatible Z N (coveredLeviCenterCharacter B σ ω)⁻¹
        (Tensor(ε.inverse, kpBlockContragredient B ε κ H c Dᵢ π)).obj.representation from
      congrArg (fun χ => CentralCharacterCompatible Z N χ
        (Tensor(ε.inverse, kpBlockContragredient B ε κ H c Dᵢ π)).obj.representation) hχ]
  exact (Iff.intro (fun h => h.of_equiv E) (fun h => h.of_equiv E.symm)).trans
    (compatible_contragredient_iff hN A.isSmooth (coveredLeviCenterCharacter B σ ω))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coveredLeviBlockPowerTensor_blockRealPowerTwist_apply
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε)
    (a : Fin B.length → ℝ) (x : N)
    (w : PiTensorProduct ℂ (fun i => letI := (Dᵢ i).topology; (π i).obj)) :
    letI := D.topology
    (Tensor(ε, kpBlockRealPowerTwist B ε κ H c Dᵢ π a)).obj.representation x w =
      (coveredLeviBlockRealPowerCharacter B σ a x.val : ℂ) • (Tensor(ε, π)).obj.representation x w := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let π' := kpBlockRealPowerTwist B ε κ H c Dᵢ π a
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let V' := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π' i)
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquiv B e σ
  obtain ⟨y, hy⟩ := p.surjective (j.symm x)
  have hx : j (p.projection y) = x := (congrArg j hy).trans (j.apply_symm_apply x)
  rw [← hx]
  have hpr : coveredLeviBlockProjection B σ (j (p.projection y)).val = fun i => (y i).val.right := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    rfl
  let scalar (i : Fin B.length) : ℂ := kpRealPowerCharacter (projection (σᵢ i)) (a i) (y i).val
  have hχ : (coveredLeviBlockRealPowerCharacter B σ a (j (p.projection y)).val : ℂ) = ∏ i, scalar i := by
    simp only [coe_coveredLeviBlockRealPowerCharacter, hpr, scalar, coe_kpRealPowerCharacter,
      Complex.ofReal_prod]
    rfl
  have h₁ : (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V').obj.representation
      (j (p.projection y)) = FiniteTensor.external (fun i => (V' i).obj.representation) y :=
    coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V' y
  have h₂ : (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
      (j (p.projection y)) = FiniteTensor.external (fun i => (V i).obj.representation) y :=
    coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V y
  change (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V').obj.representation
    (j (p.projection y)) w = (coveredLeviBlockRealPowerCharacter B σ a (j (p.projection y)).val : ℂ) •
      (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
        (j (p.projection y)) w
  rw [h₁, h₂, hχ]
  let ρ (i : Fin B.length) := (V i).obj.representation
  let ρ' (i : Fin B.length) := (V' i).obj.representation
  change FiniteTensor.external ρ' y w = (∏ i, scalar i) • FiniteTensor.external ρ y w
  induction w using PiTensorProduct.induction_on with
  | smul_tprod t w =>
    have e₁ : FiniteTensor.external ρ' y (PiTensorProduct.tprod ℂ w) =
        PiTensorProduct.tprod ℂ (fun i => ρ' i (y i) (w i)) := FiniteTensor.external_tprod ρ' y w
    have e₂ : FiniteTensor.external ρ y (PiTensorProduct.tprod ℂ w) =
        PiTensorProduct.tprod ℂ (fun i => ρ i (y i) (w i)) := FiniteTensor.external_tprod ρ y w
    have hscalar : PiTensorProduct.tprod ℂ (fun i => ρ' i (y i) (w i)) =
        (∏ i, scalar i) • PiTensorProduct.tprod ℂ (fun i => ρ i (y i) (w i)) :=
      MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ) scalar (fun i => ρ i (y i) (w i))
    have key : FiniteTensor.external ρ' y (PiTensorProduct.tprod ℂ w) =
        (∏ i, scalar i) • FiniteTensor.external ρ y (PiTensorProduct.tprod ℂ w) :=
      e₁.trans (hscalar.trans (congrArg (fun u => (∏ i, scalar i) • u) e₂.symm))
    simp only [map_smul]
    exact (congrArg (fun u => t • u) key).trans (smul_comm t _ _)
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Block real powers with zero size-weighted sum preserve central compatibility. -/
theorem coveredLeviBlockPowerTensor_realPowerTwist_compatible_iff
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε)
    (a : Fin B.length → ℝ) (ha : ∑ i, (B.size i : ℝ) * a i = 0)
    (ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI := D.topology
    Comp(ε, kpBlockRealPowerTwist B ε κ H c Dᵢ π a, ω) ↔ Comp(ε, π, ω) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let W : Type v := PiTensorProduct ℂ (fun i : Fin B.length => letI := (Dᵢ i).topology; (π i).obj)
  let ρ₀ : Representation ℂ N W := (Tensor(ε, π)).obj.representation
  let ρ₁ : Representation ℂ N W :=
    (Tensor(ε, kpBlockRealPowerTwist B ε κ H c Dᵢ π a)).obj.representation
  have h (z : Z) (hz : z.val ∈ N) (w : W) : ρ₁ ⟨z.val, hz⟩ w = ρ₀ ⟨z.val, hz⟩ w := by
    have h₁ := coveredLeviBlockPowerTensor_blockRealPowerTwist_apply B e σ he D ε κ H c m hexp Dᵢ hB
      π a ⟨z.val, hz⟩ w
    have h₂ : coveredLeviBlockRealPowerCharacter B σ a z.val = 1 :=
      coveredLeviBlockRealPowerCharacter_eq_one_onCenter_of_weighted_sum_zero B σ a ha
        (coveredLeviAmbientCenterEquiv B σ z)
    rw [h₂, Units.val_one, one_smul] at h₁
    exact h₁
  change CentralCharacterCompatible Z N (coveredLeviCenterCharacter B σ ω) ρ₁ ↔
    CentralCharacterCompatible Z N (coveredLeviCenterCharacter B σ ω) ρ₀
  exact ⟨fun h' z hz w => (h z hz w).symm.trans (h' z hz w),
    fun h' z hz w => (h z hz w).trans (h' z hz w)⟩

end Langlands.KazhdanPatterson
