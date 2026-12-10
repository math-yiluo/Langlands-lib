import Langlands.AllField.Representation.Induction.BlockFactors
import Langlands.BaseChange.IwahoriSliceTrace
import Langlands.BaseChange.NormalizedParabolicConstantTermUnit
import Langlands.BaseChange.RotationCosetConstantTerm
import Langlands.Representation.Induction.CompactQuotientProof

/-! # Iwahori fixed vectors in the blocks of normalized induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet GeneralLinear Geometric IwahoriSliceTrace
  TwistedVanDijk ValuativeRel

universe u uV

variable (F : Type u) [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape (n + 1))

local notation "G" => GeneralLinear (n + 1) F
local notation "S" => BlockShape.singletons (n + 1)
local notation "I" => J0 F (blkOf S)
local notation "W" => MinimalRepresentatives B S
local notation "J" => (fun i : Fin B.length => J0 F (Fin.val : Fin (B.size i) → ℕ))

private theorem conj_leviBlocks_mem_iwahori (w : W) {x : B.Levi F}
    (hx : x ∈ Subgroup.pi Set.univ J) :
    permutation (n + 1) F w.val * B.leviEmbedding F x * (permutation (n + 1) F w.val)⁻¹ ∈ I := by
  let r := permutation (n + 1) F w.val
  have hentry (y : B.Levi F) (hy : y ∈ Subgroup.pi Set.univ J) :
      InOrd (blkOf S) (r * B.leviEmbedding F y * r⁻¹).val := by
    rw [inOrd_singletons_iff]
    have hbound (a b : Fin (n + 1)) :
        valuation F ((r * B.leviEmbedding F y * r⁻¹).val a b) ≤ 1 ∧
          (b < a → valuation F ((r * B.leviEmbedding F y * r⁻¹).val a b) < 1) := by
      rw [permutation_conjugate_entry]
      obtain ⟨⟨i, s⟩, hs⟩ := B.indexEquiv.surjective (w.val⁻¹ a)
      obtain ⟨⟨j, t⟩, ht⟩ := B.indexEquiv.surjective (w.val⁻¹ b)
      change B.index i s = w.val⁻¹ a at hs
      change B.index j t = w.val⁻¹ b at ht
      rw [← hs, ← ht]
      by_cases hij : i = j
      · subst j
        rw [B.leviEmbedding_apply_same]
        have hmem : y i ∈ J i := hy i (Set.mem_univ _)
        refine ⟨(hmem.1 s t).1, fun hba => (hmem.1 s t).2 ?_⟩
        have hst : w.val (B.index i t) < w.val (B.index i s) := by
          rw [ht, hs]
          simpa using hba
        exact (w.property.1 i).lt_iff_lt.mp hst
      · rw [B.leviEmbedding_apply_ne F y s t hij, map_zero]
        exact ⟨zero_le_one, fun _ => zero_lt_one⟩
    exact ⟨fun a b => (hbound a b).1, fun a b hab => (hbound a b).2 hab⟩
  refine ⟨hentry x hx, ?_⟩
  simpa only [map_inv, mul_inv_rev, inv_inv, mul_assoc] using
    hentry x⁻¹ ((Subgroup.pi Set.univ J).inv_mem hx)

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))

local notation "T" => LocalFieldData.ofInstances F

/-- A nonzero standard Iwahori fixed vector in a normalized product induction forces
nonzero standard Iwahori fixed vectors in every inducing factor. -/
def StandardIwahoriInducedBlocksStatement : Prop :=
  fixedVectors ((T).normalizedProductInduced B π) I ≠ ⊥ →
    ∀ i, fixedVectors (π i) (J i) ≠ ⊥

set_option maxHeartbeats 650000 in
theorem standardIwahoriInducedBlocks : StandardIwahoriInducedBlocksStatement F B π := by
  intro hfix i hbot
  let P := B.parabolic F
  let τ := twist ((T).parabolicHalfModulus B) ((B.blockTensor π).comp (B.leviProjection F))
  let r (w : W) := (permutation (n + 1) F w.val)⁻¹
  let L : Subgroup (B.Levi F) := Subgroup.pi Set.univ J
  have hLeviBot : fixedVectors (B.blockTensor π) L = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := FiniteTensor.fixedVectors_external_le π J hx
    have hmap : PiTensorProduct.map (fun j => (fixedVectors (π j) (J j)).subtype) = 0 := by
      apply PiTensorProduct.ext
      ext v
      rw [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
      apply (PiTensorProduct.tprod ℂ).map_coord_zero i
      exact (Submodule.eq_bot_iff _).mp hbot _ (v i).property
    rw [hmap, LinearMap.zero_apply] at hy
    exact hy.symm
  apply hfix
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  change f ∈ fixedVectors (Induction.smoothInduced P τ) I at hf
  have hzero (w : W) : Induction.eval P τ f (r w) = 0 := by
    apply (Submodule.eq_bot_iff _).mp hLeviBot
    intro l
    let m : B.Levi F := l
    let p : P := B.leviInParabolic F m
    let j : G := (r w)⁻¹ * p.val * r w
    have hj : j ∈ I := by
      simpa only [j, p, r, m, inv_inv, B.leviInParabolic_val] using
        conj_leviBlocks_mem_iwahori F B w l.property
    have hpos : (p : G) * r w = r w * j := by dsimp [j]; group
    have h : τ p (Induction.eval P τ f (r w)) = Induction.eval P τ f (r w) :=
      (Induction.eval_covariant P τ f p (r w)).symm.trans
        ((congrArg (Induction.eval P τ f) hpos).trans
          (Induction.eval_mul_of_mem_fixedVectors P τ I hf ⟨j, hj⟩ (r w)))
    have hm : m ∈ (leviIntegralCompacts F B : Set (B.Levi F)) := by
      rw [coe_leviIntegralCompacts]
      intro k
      have hk : m k ∈ J k := l.property k (Set.mem_univ _)
      exact ⟨fun a b => (Valuation.mem_integer_iff _ _).mpr (hk.1 a b).1,
        fun a b => (Valuation.mem_integer_iff _ _).mpr (hk.2 a b).1⟩
    change ((T).parabolicHalfModulus B p : ℂ) •
      B.blockTensor π (B.leviProjection F p) (Induction.eval P τ f (r w)) = _ at h
    rw [(T).parabolicHalfModulus_section B m, leviHalfModulus_eq_one_of_mem_leviIntegralCompacts F B m hm,
      Units.val_one, one_smul, B.leviProjection_section] at h
    exact h
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change Induction.eval P τ f g = 0
  obtain ⟨w, hw⟩ := (parabolicParahoricRepresentative_bijective F n B S).2
    (DoubleCoset.mk P I g)
  obtain ⟨p, hp, j, hj, he⟩ := DoubleCoset.eq.mp hw
  rw [RotationCosetConstantTerm.lift_permutation_inv w.val] at he
  change g = p * r w * j at he
  calc
    Induction.eval P τ f g = Induction.eval P τ f (p * r w * j) :=
      congrArg (Induction.eval P τ f) he
    _ = Induction.eval P τ f (p * r w) :=
      Induction.eval_mul_of_mem_fixedVectors P τ I hf ⟨j, hj⟩ (p * r w)
    _ = τ ⟨p, hp⟩ (Induction.eval P τ f (r w)) :=
      Induction.eval_covariant P τ f ⟨p, hp⟩ (r w)
    _ = 0 := by rw [hzero, map_zero]

end Langlands.BaseChange
