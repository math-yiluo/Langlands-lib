import Langlands.Covering.KazhdanPatterson.MetaplecticTensorCoinduction
import Langlands.Covering.KazhdanPatterson.CoverJacquetCentralDifference
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Unitary.CountableDualAdmissible
import Langlands.Representation.Unitary.UnitarizabilityContinuationProof

/-! # The equal-factor coefficient in power-tensor coinduction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar determinant blockSum)
open Shahidi ClosedSemidirect
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_surjective)
open Langlands.Weil.InductionSemisimplicity (evaluationOne)
open scoped BigOperators commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear ((r + 1) + (r + 1)) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (κ : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "hr" => (Nat.succ_pos r)
local notation "B" => (twoBlocks (r + 1) (r + 1) hr hr)
local notation "L" => (leviPreimage B σ)
local notation "N" => (coveredLeviPowerSubgroup B n σ)
local notation "κs" => (fun i : Fin 2 => κ (BlockShape.size B i))
local notation "η" => (CentralTwoCocycle.pointwiseMul (κ (r + 1)) (determinantTwist H c))
local notation "S" => (determinantPowerSubgroup n (r + 1) F)

variable (m : NormalizedTwoCocycle.MapData
  (blockLeviCocycle (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r))
    (fun i : Fin 2 => κ (BlockShape.size (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r)) i)) H c)
  σ (MonoidHom.id (rootsOfUnity n F)) (BlockShape.leviEmbedding (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r)) F))

local notation "j₀" => (coveredLeviBlockInclusion B σ κs H c m 0)
local notation "j₁" => (coveredLeviBlockInclusion B σ κs H c m 1)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockProjection_inclusion (i : Fin 2) (x : (twistedBlockCocycle B κs H c i).Extension) :
    coveredLeviBlockProjection B σ (coveredLeviBlockInclusion B σ κs H c m i x) =
      leviBlockInclusion B i x.right := by
  apply (B).leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem projection_firstBlock (x : (η).Extension) :
    projection σ (j₀ x).val = blockSum (x.right, 1) := by
  change (B).leviEmbedding F (leviBlockInclusion B 0 x.right) = _
  rw [twoBlocks_leviEmbedding]
  rfl

include hA in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpFirstBlock_pow_center (x : (η).Extension) (b : Fˣ)
    (hx : x.right = scalar b) : (j₀ x) ^ n ∈ Subgroup.center L := by
  rw [Subgroup.mem_center_iff]
  intro y
  have hy : projection σ y.val = blockSum (n := r + 1) (m := r + 1)
      (coveredLeviBlockProjection B σ y 0, coveredLeviBlockProjection B σ y 1) := by
    rw [← leviEmbedding_coveredLeviBlockProjection B σ y, twoBlocks_leviEmbedding]
    rfl
  have he : projection σ ⁅(j₀ x).val, y.val⁆ = 1 := by
    rw [map_commutatorElement, projection_firstBlock, hx, hy, commutatorElement_eq_one_iff_commute]
    change blockSum (n := r + 1) (m := r + 1) (scalar b, 1) * blockSum (_, _) =
      blockSum (_, _) * blockSum (n := r + 1) (m := r + 1) (scalar b, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (Matrix.GeneralLinearGroup.scalar_commute b _)
      (by exact (one_mul _).trans (mul_one _).symm)
  apply Subtype.ext
  change y.val * ((j₀ x).val ^ n) = (j₀ x).val ^ n * y.val
  exact (pow_mul_eq_mul_pow_of_commutator_mem_center n (σ.ker_projection_le_center he)
    (σ.ker_projection_pow n hA _ he)).symm

include hA in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockCover_mem_center_of_scalar_power (x : (η).Extension) (b : Fˣ)
    (hx : x.right = scalar (b ^ n)) : x ∈ Subgroup.center (η).Extension := by
  obtain ⟨y, hy⟩ := projection_surjective η (scalar b)
  have hcen : y ^ n ∈ Subgroup.center (η).Extension := by
    rw [Subgroup.mem_center_iff]
    intro g
    have he : projection η ⁅y, g⁆ = 1 := by
      rw [map_commutatorElement, hy, commutatorElement_eq_one_iff_commute]
      exact Matrix.GeneralLinearGroup.scalar_commute b _
    exact (pow_mul_eq_mul_pow_of_commutator_mem_center n ((η).ker_projection_le_center he)
      ((η).ker_projection_pow n hA _ he)).symm
  have hk : x * (y ^ n)⁻¹ ∈ (projection η).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hy, ← map_pow scalar,
      show projection η x = scalar (b ^ n) from hx, mul_inv_cancel]
  have he := (Subgroup.center (η).Extension).mul_mem ((η).ker_projection_le_center hk) hcen
  rwa [inv_mul_cancel_right] at he

variable (D₀ : ∀ s, LocalSplitData (projection ((κ s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (π : letI : TopologicalSpace ((κ (r + 1)).pointwiseMul (determinantTwist H c)).Extension :=
      (D₀ (r + 1)).topology;
    GenuineSmoothRep.{u, u, u} (inl ((κ (r + 1)).pointwiseMul (determinantTwist H c))) ε)

local notation "Dᵢ" => (fun i : Fin 2 => D₀ (BlockShape.size B i))
set_option quotPrecheck false in
set_option hygiene false in
local notation "πᵢ" => (twoBlocksFamily (T := fun s =>
  letI : TopologicalSpace (CentralTwoCocycle.pointwiseMul (κ s) (determinantTwist H c)).Extension :=
    (D₀ s).topology
  GenuineSmoothRep.{u, u, u} (inl (CentralTwoCocycle.pointwiseMul (κ s) (determinantTwist H c))) ε)
    hr hr π π)
local notation "X" => (coveredLeviBlockPowerTensor B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two πᵢ)
local notation "C" => (coveredLeviPowerCoinduction B n σ hn D ε X)
local notation "T" => (kpParabolicTriple σ D hn B)

private def powerPair (x y : (η).Extension) (hx : x.right ∈ S) (hy : y.right ∈ S) :
    ∀ i, powerFactorPreimage B n κs H c i :=
  Pi.mulSingle 1 ⟨y, hy⟩ * Pi.mulSingle 0 ⟨x, hx⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem powerPair_projection (x y : (η).Extension) (hx : x.right ∈ S) (hy : y.right ∈ S) :
    (coveredLeviPowerEquiv B n σ
      ((localAmbientPowerPresentation B n κs H c σ m hA Nat.zero_lt_two).projection
        (powerPair κ H c x y hx hy))).val = j₁ y * j₀ x := by
  rw [powerPair, map_mul, map_mul]
  change _ * _ = _
  rw [coveredLeviPowerEquiv_projection_mulSingle, coveredLeviPowerEquiv_projection_mulSingle]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem powerPair_zero (x y : (η).Extension) (hx : x.right ∈ S) (hy : y.right ∈ S) :
    powerPair κ H c x y hx hy 0 = ⟨x, hx⟩ := by
  rw [powerPair, Pi.mul_apply, Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.mulSingle_eq_same, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem powerPair_one (x y : (η).Extension) (hx : x.right ∈ S) (hy : y.right ∈ S) :
    powerPair κ H c x y hx hy 1 = ⟨y, hy⟩ := by
  rw [powerPair, Pi.mul_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one]

set_option maxHeartbeats 20000000 in
/-- The nonzero central difference is realized on the normalized upper Jacquet
module of the coinduction of two equal admissible unitary factors. -/
theorem exists_kpPowerCoinduction_centralDifference
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hπa : letI : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology; π.obj.IsAdmissible)
    (hπi : letI : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology; π.obj.IsIrreducible)
    (b : letI : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology;
      InvariantPositiveForm π.obj.representation) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear ((r + 1) + (r + 1)) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear ((r + 1) + (r + 1)) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    let θ := trivialRadicalCharacter T
    let I := θ.normalizedInductionFunctor.obj (C).obj
    let J := θ.normalizedLocalizationFunctor.obj I
    ∃ (z : Subgroup.center L) (c₀ : ℂ) (v : (C).obj) (f : I),
      (∀ w : (C).obj, (C).obj.representation z.val w = c₀ • w) ∧
      (∀ x : σ.Extension, θ.eval (T).halfModulus (C).obj.representation f x = 0 ∨
        ∃ p : (T).P, θ.eval (T).halfModulus (C).obj.representation f x =
          θ.inducingRepresentation (C).obj.representation p v) ∧
      let q : J := Jacquet.Localization.mk I.representation (T).U θ.theta f
      J.representation z.val q ≠ c₀ • q := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear ((r + 1) + (r + 1)) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F _
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup (GeneralLinear ((r + 1) + (r + 1)) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F _
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let _ : ∀ i, TopologicalSpace (powerFactorPreimage B n κs H c i) :=
    fun i => powerFactorPreimageTopology B n κs H c i (Dᵢ i)
  classical
  let V := fun i => (blockPowerRestriction B n ε κs H c Dᵢ i).obj (πᵢ i)
  let bᵢ (i : Fin 2) : letI := (Dᵢ i).topology; InvariantPositiveForm (πᵢ i).obj.representation := by
    cases i using Fin.cases with
    | zero => exact b
    | succ j =>
      cases j using Fin.cases with
      | zero => exact b
      | succ k => exact k.elim0
  obtain ⟨hXa, bX, hXform⟩ := coveredLeviBlockPowerTensor_exists_positiveForm
    B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two πᵢ (by intro i; fin_cases i <;> exact hπa) bᵢ
  have hCa := (coveredLeviPowerCoinduction_admissible_and_isUnitarizable B n σ hn D ε X hXa ⟨bX⟩).1
  have := hπi
  have : Nontrivial π.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (η).Extension) π.obj.representation.asModule
  obtain ⟨a, ha⟩ := exists_ne (0 : π.obj)
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover η (D₀ (r + 1)) π.obj hπi
  let aᵢ (i : Fin 2) : (V i).obj := by
    cases i using Fin.cases with
    | zero => exact a
    | succ j =>
      cases j using Fin.cases with
      | zero => exact a
      | succ k => exact k.elim0
  let aT : (X).obj := PiTensorProduct.tprod ℂ aᵢ
  let v : (C).obj := Clifford.extendByZero N (X).obj.representation aT
  let ell : Module.Dual ℂ (C).obj :=
    (CountableDual.rightFunctional bX.toInnerProductCore aT).comp
      (evaluationOne N (X).obj.representation).toLinearMap
  let p := localAmbientPowerPresentation B n κs H c σ m hA Nat.zero_lt_two
  let q := (coveredLeviPowerEquiv B n σ).toMonoidHom.comp p.projection
  have hq (x y : (η).Extension) (hx : x.right ∈ S) (hy : y.right ∈ S) :
      (q (powerPair κ H c x y hx hy)).val = j₁ y * j₀ x :=
    powerPair_projection σ hA κ H c m x y hx hy
  have hact (t : ∀ i, powerFactorPreimage B n κs H c i) :
      (X).obj.representation (q t) = FiniteTensor.external (fun i => (V i).obj.representation) t :=
    coveredLeviPowerTensor_projection B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two V t
  let t₀ := sectionMap η (scalar (n := r + 1) ϖ)
  let s := t₀ ^ n
  have hs₀ : s.right = scalar (ϖ ^ n) := by
    change projection η (t₀ ^ n) = _
    rw [map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap, map_pow]
  have hsp : s.right ∈ S := by
    rw [hs₀, map_pow scalar, mem_determinantPowerSubgroup, map_pow]
    exact ⟨determinant (scalar (n := r + 1) ϖ), rfl⟩
  let zN := q (powerPair κ H c s 1 hsp (S).one_mem)
  have hzN : zN.val = j₀ s := by
    have h := hq s 1 hsp (S).one_mem
    have h1 : j₁ (1 : (η).Extension) = 1 := map_one _
    rw [h1, one_mul] at h
    exact h
  let z : Subgroup.center L := ⟨j₀ s, by
    rw [show j₀ s = (j₀ t₀) ^ n from map_pow _ _ _]
    exact kpFirstBlock_pow_center σ hA κ H c m t₀ ϖ rfl⟩
  have hsc : s ∈ Subgroup.center (η).Extension := blockCover_mem_center_of_scalar_power hA κ H c s ϖ hs₀
  let c₀ : ℂ := χ ⟨s, hsc⟩
  have hc₀ : c₀ ≠ 0 := (χ ⟨s, hsc⟩).ne_zero
  have hp0 : powerPair κ H c s 1 hsp (S).one_mem 0 = ⟨s, hsp⟩ := by
    rw [powerPair, Pi.mul_apply, Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.mulSingle_eq_same, one_mul]
  have hp1 : powerPair κ H c s 1 hsp (S).one_mem 1 = 1 := by
    rw [powerPair, Pi.mul_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one]
    all_goals rfl
  have hzX (w : (X).obj) : (X).obj.representation zN w = c₀ • w := by
    rw [hact]
    have hop : FiniteTensor.external (fun i => (V i).obj.representation)
        (powerPair κ H c s 1 hsp (S).one_mem) = c₀ • LinearMap.id := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
        FiniteTensor.external_tprod, LinearMap.smul_apply, LinearMap.id_apply]
      have h0 : (V 0).obj.representation (powerPair κ H c s 1 hsp (S).one_mem 0) (w 0) =
          c₀ • w 0 := by
        rw [hp0]
        exact hχ ⟨s, hsc⟩ (w 0)
      have h1 : (V 1).obj.representation (powerPair κ H c s 1 hsp (S).one_mem 1) (w 1) = w 1 := by
        rw [hp1, map_one, Module.End.one_apply]
      have hpure : (fun i => (V i).obj.representation (powerPair κ H c s 1 hsp (S).one_mem i) (w i)) =
          Function.update w 0 (c₀ • w 0) := by
        have hu0 : Function.update w 0 (c₀ • w 0) 0 = c₀ • w 0 := Function.update_self _ _ _
        have hu1 : Function.update w 0 (c₀ • w 0) 1 = w 1 :=
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
        funext i
        fin_cases i
        · exact h0.trans hu0.symm
        · exact h1.trans hu1.symm
      refine (congrArg (PiTensorProduct.tprod ℂ) hpure).trans ?_
      rw [MultilinearMap.map_update_smul, Function.update_eq_self]
    exact LinearMap.congr_fun hop w
  have hzc : zN.val ∈ Subgroup.center L := by
    rw [hzN]
    exact z.property
  have hzC (w : (C).obj) : (C).obj.representation z.val w = c₀ • w := by
    have h := coind_apply_eq_smul_of_center N (X).obj.representation zN hzc c₀ hzX w
    rw [hzN] at h
    exact h
  let j (x : GeneralLinear (r + 1) F) := j₀ (sectionMap η x)
  let Mx (x : GeneralLinear (r + 1) F) := kpSignedBlockConjugation σ hn hr (j x) * (j x)⁻¹
  have hj (x : GeneralLinear (r + 1) F) : projection σ (j x).val = blockSum (x, 1) :=
    projection_firstBlock σ κ H c m (sectionMap η x)
  have hm (x : GeneralLinear (r + 1) F) : Mx x ∈ N ↔ x ∈ S := by
    have hp0 : coveredLeviBlockProjection B σ (j x) 0 = x :=
      (congrFun (blockProjection_inclusion σ κ H c m 0 (sectionMap η x)) 0).trans rfl
    have hp1 : coveredLeviBlockProjection B σ (j x) 1 = 1 :=
      (congrFun (blockProjection_inclusion σ κ H c m 0 (sectionMap η x)) 1).trans rfl
    have e0 : coveredLeviBlockProjection B σ (Mx x) 0 = x⁻¹ := by
      simp only [Mx, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
        kpSignedBlockConjugation_blockProjection_zero, hp0, hp1]
      exact one_mul _
    have e1 : coveredLeviBlockProjection B σ (Mx x) 1 = x := by
      simp only [Mx, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
        kpSignedBlockConjugation_blockProjection_one, hp0, hp1, inv_one]
      exact mul_one _
    change coveredLeviBlockProjection B σ (Mx x) ∈ (blockPowerQuotientMap B n).ker ↔ _
    rw [mem_blockPowerQuotientMap_ker_iff, Fin.forall_fin_two, e0, e1]
    exact ⟨fun h => h.2, fun h => ⟨(S).inv_mem h, h⟩⟩
  let coeff (t : (η).Extension) := b.inner a (π.obj.representation t a)
  have hconjCoeff (t : (η).Extension) : coeff t⁻¹ = starRingEnd ℂ (coeff t) := by
    change b.inner a (π.obj.representation t⁻¹ a) = starRingEnd ℂ (b.inner a (π.obj.representation t a))
    rw [b.conj_inner_symm, ← b.invariant t a (π.obj.representation t⁻¹ a),
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hcoeffPower (x : GeneralLinear (r + 1) F) (hx : x ∈ S) :
      ell ((C).obj.representation (Mx x) v) = ((Complex.normSq (coeff (sectionMap η x)) : ℝ) : ℂ) := by
    let t := sectionMap η x
    have ht : t.right ∈ S := hx
    have ht' : t⁻¹.right ∈ S := (S).inv_mem ht
    have hMx : Mx x = (q (powerPair κ H c t⁻¹ t ht' ht)).val := by
      refine Eq.trans ?_ (hq t⁻¹ t ht' ht).symm
      change kpSignedBlockConjugation σ hn hr (j₀ t) * (j₀ t)⁻¹ = j₁ t * j₀ t⁻¹
      rw [(kpSignedBlockConjugation_blockInclusion_of_power σ hn hr hA κ H c m t ht).1]
      exact congrArg (fun y => j₁ t * y) (map_inv j₀ t).symm
    have hvec : (X).obj.representation (q (powerPair κ H c t⁻¹ t ht' ht)) aT =
        PiTensorProduct.tprod ℂ
          (fun i => (V i).obj.representation (powerPair κ H c t⁻¹ t ht' ht i) (aᵢ i)) := by
      rw [hact]
      exact FiniteTensor.external_tprod _ _ _
    change bX.inner aT ((Clifford.extendByZero N (X).obj.representation aT).val (1 * Mx x)) = _
    rw [one_mul, hMx, Clifford.extendByZero_apply_of_mem _ (q (powerPair κ H c t⁻¹ t ht' ht)).property,
      hvec]
    refine (hXform aᵢ
      (fun i => (V i).obj.representation (powerPair κ H c t⁻¹ t ht' ht i) (aᵢ i))).trans ?_
    refine (Fin.prod_univ_two _).trans ?_
    rw [powerPair_zero κ H c t⁻¹ t ht' ht, powerPair_one κ H c t⁻¹ t ht' ht]
    change coeff t⁻¹ * coeff t = _
    rw [hconjCoeff, mul_comm, Complex.mul_conj]
  have hnon (x : GeneralLinear (r + 1) F) : 0 ≤ (ell ((C).obj.representation (Mx x) v)).re := by
    by_cases hx : x ∈ S
    · rw [hcoeffPower x hx, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    · change 0 ≤ (bX.inner aT ((Clifford.extendByZero N (X).obj.representation aT).val (1 * Mx x))).re
      rw [one_mul, Clifford.extendByZero_apply_of_not_mem _ (fun h => hx ((hm x).mp h))]
      rw [CountableDual.inner_zero_right, Complex.zero_re]
  have hpos (k : ℕ) :
      let x := scalar (n := r + 1) ((ϖ ^ (k * n))⁻¹)
      0 < (ell ((C).obj.representation (Mx x) v)).re := by
    let x := scalar (n := r + 1) ((ϖ ^ (k * n))⁻¹)
    let t := sectionMap η x
    have ht : t.right = scalar ((ϖ ^ k)⁻¹ ^ n) := by
      change scalar (n := r + 1) ((ϖ ^ (k * n))⁻¹) = _
      rw [inv_pow, ← pow_mul]
    have hp : x ∈ S := by
      change t.right ∈ S
      rw [ht, map_pow scalar, mem_determinantPowerSubgroup, map_pow]
      exact ⟨determinant (scalar (n := r + 1) ((ϖ ^ k)⁻¹)), rfl⟩
    have hcen := blockCover_mem_center_of_scalar_power hA κ H c t ((ϖ ^ k)⁻¹) ht
    have hne : coeff t ≠ 0 := by
      have hx := hχ ⟨t, hcen⟩ a
      change b.inner a (π.obj.representation t a) ≠ 0
      rw [hx, CountableDual.inner_smul_right]
      exact mul_ne_zero (χ ⟨t, hcen⟩).ne_zero
        (fun h => ha (b.definite a h))
    change 0 < (ell ((C).obj.representation (Mx x) v)).re
    rw [hcoeffPower x hp, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hne
  have hzproj : projection σ z.val.val = blockSum (scalar (ϖ ^ n), 1) := by
    change projection σ (j₀ s).val = _
    rw [projection_firstBlock, hs₀]
  obtain ⟨f, hf, hq⟩ := exists_kpJacquet_centralDifference_of_blockCoefficients σ D hn hϖ
    (C).obj hCa z.val hzproj c₀ hc₀ hzC v ell j hj hnon hpos
  exact ⟨z, c₀, v, f, hzC, hf, hq⟩

end Langlands.KazhdanPatterson
