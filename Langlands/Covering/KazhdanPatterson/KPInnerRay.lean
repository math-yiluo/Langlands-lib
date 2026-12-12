import Langlands.Covering.KazhdanPatterson.KPTemperedSufficiency
import Langlands.Covering.KazhdanPatterson.KPUnitDiscTensor
import Langlands.Covering.KazhdanPatterson.KPLeviJacquetCentralPolynomials
import Langlands.Covering.KazhdanPatterson.KPUniformMaximalStrictSpectra
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Representation.Aubert.General.CentralCharacterInheritance
import Langlands.Group.GL.OneBlockShape

/-! # Jacquet rays for initial segments of a block -/

noncomputable section

open Polynomial

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits torus)
open NormalizedTwoCocycle.Extension (projection)
open ProductLeviChamber (fund)
open Geometric (blockIndex)
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

universe u

private theorem discInduction_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (b : ℂ) (hb : ‖b‖ = 1) (h : ∀ v, A v = b • v) : DiscInduction A := by
  intro P h0 hstep v
  exact hstep b hb.le v (by rw [h, sub_self]; exact h0)

private theorem monic_of_equiv {G : Type*} [Group G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W} (e : ρ.Equiv τ) (z : G)
    (h : ∃ p : ℂ[X], p.Monic ∧ aeval (τ z) p = 0) :
    ∃ p : ℂ[X], p.Monic ∧ aeval (ρ z) p = 0 := by
  obtain ⟨p, hp, h0⟩ := h
  refine ⟨p, hp, ?_⟩
  ext v
  apply e.toLinearEquiv.injective
  change e.toIntertwiningMap (aeval (ρ z) p v) = e.toIntertwiningMap 0
  rw [CentralEigenspaceSplitting.intertwining_aeval e.toIntertwiningMap z p v, h0,
    LinearMap.zero_apply, map_zero]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (π : KPGenuineSmoothRep.{u, u} σ D.topology ε)


theorem projection_maximal_diagonal (i : Fin (s - 1)) :
    projection σ (kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape s i) 1).val =
      diagonalUnits (fun a : Fin s => if a.val < i.val + 1 then (LocalFieldData.ofInstances F).uniformizerUnit ^ n else 1) := by
  rw [projection_kpLeviPrefixUniformizerPower_maximal]
  change diagonalUnits (fun a : Fin s => (LocalFieldData.ofInstances F).uniformizerUnit ^ ((n • fund s (i.val + 1)) a)) = _
  congr 1
  funext a
  by_cases ha : a.val < i.val + 1 <;> simp [fund, ha]

set_option maxHeartbeats 1000000 in
private theorem discInduction_maximal (i : Fin (s - 1))
    (hirr : letI := D.topology; π.obj.IsIrreducible)
    (hbound : HasBoundedKPMaximalJacquetSpectra σ D hn ε π) :
    letI := D.topology
    let B := kpMaximalJacquetShape s i
    DiscInduction (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation
      (kpLeviPrefixUniformizerPower σ B 1)) := by
  let := D.topology
  let := D.isTopologicalGroup
  let B := kpMaximalJacquetShape s i
  let I := BlockShape.leviRootSubsetEquiv s B
  have hI : kpRootShape s I = B := kpRootShape_leviRootSubsetEquiv s B
  let z := kpMaximalCutTestElement σ i I
  let x := kpLeviPrefixUniformizerPower σ B 1
  have hx : kpShapeLeviEquiv σ D I hI z = x := by
    apply Subtype.ext
    rw [kpShapeLeviEquiv_coe]
    rfl
  have hcomm : ∀ m ∈ kpStandardLevi σ I, Commute x.val m := by
    intro m hm
    have hm' : m ∈ leviPreimage B σ := by rw [← hI]; exact hm
    exact congrArg (fun y : leviPreimage B σ => y.val) (Subgroup.mem_center_iff.mp
      (kpLeviPrefixUniformizerPower_mem_center σ B 1) ⟨m, hm'⟩).symm
  let W := SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj
  have hw : W.IsIrreducible :=
    (Langlands.isIrreducible_comp_continuousMulEquiv_iff π.obj.representation
      (kpWholeLeviEquiv σ D)).mpr hirr
  have hp := kpLeviJacquet_exists_monic_aeval_eq_zero σ D hn (Finset.subset_univ I) W hw
    x.val (kpLeviPrefixUniformizerPower_maximal_mem_kpStandardLevi σ i ∅) hcomm
  have h := monic_of_equiv (SmoothRep.equivOfIso (kpNormalizedJacquetShapeIso σ D hn ε I hI π)) z hp
  change ∃ p : ℂ[X], p.Monic ∧ aeval (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation
    (kpShapeLeviEquiv σ D I hI z)) p = 0 at h
  rw [hx] at h
  exact (hbound i).discInduction h

private theorem discInduction_full (B : BlockShape s) (a : Fˣ)
    (hunit : letI := D.topology; Nonempty (UnitaryCentralCharacter π.obj.representation)) :
    letI := D.topology
    let x := coverScalarPower σ n a
    let z : leviPreimage B σ := ⟨x, center_le_leviPreimage B σ
      (coverScalarPower_mem_center σ n (fun b => Subtype.ext b.property) a)⟩
    DiscInduction (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation z) := by
  let := D.topology
  let : LocallyCompactSpace (GeneralLinear s F) := LocalFieldTopology.generalLinear_locallyCompactSpace F s
  let : NonarchimedeanGroup (GeneralLinear s F) := LocalFieldTopology.generalLinear_nonarchimedean F s
  let := D.locallyCompactSpace
  let := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  obtain ⟨c⟩ := hunit
  let z : Subgroup.center σ.Extension := ⟨_, coverScalarPower_mem_center σ n (fun b => Subtype.ext b.property) a⟩
  exact discInduction_scalar _ _ (c.norm_eq_one z)
    (Aubert.General.normalizedJacquet_ambientCenter_acts T.U T.M T.closed_U T.normalizes
      (center_le_leviPreimage B σ) π.obj c z)

/-- An initial segment induces a one-block or two-block refinement. On its
normalized Jacquet module the corresponding diagonal power admits disc induction. -/
theorem exists_inner_ray (hs : 0 < s) (hirr : letI := D.topology; π.obj.IsIrreducible)
    (hunit : letI := D.topology; Nonempty (UnitaryCentralCharacter π.obj.representation))
    (hbound : HasBoundedKPMaximalJacquetSpectra σ D hn ε π)
    (P : Fin s → Prop) [DecidablePred P] (hP : ∀ a b, a ≤ b → P b → P a) :
    letI := D.topology
    ∃ (B : BlockShape s) (z : leviPreimage B σ),
      (∀ a b, blockIndex B a = blockIndex B b ↔ (P a ↔ P b)) ∧
      projection σ z.val = diagonalUnits (fun a => if P a then (LocalFieldData.ofInstances F).uniformizerUnit ^ n else 1) ∧
      projection σ z.val ∈ determinantPowerSubgroup n s F ∧
      DiscInduction (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation z) := by
  let := D.topology
  by_cases hc : ∀ a b, P a ↔ P b
  · let B := oneBlock s hs
    let a : Fˣ := if P ⟨0,hs⟩ then (LocalFieldData.ofInstances F).uniformizerUnit else 1
    let z : leviPreimage B σ := ⟨coverScalarPower σ n a, center_le_leviPreimage B σ
      (coverScalarPower_mem_center σ n (fun b => Subtype.ext b.property) a)⟩
    refine ⟨B, z, fun i j => iff_of_true ?_ (hc i j), ?_, ?_, discInduction_full σ D hn ε π B a hunit⟩
    · exact Subsingleton.elim (α := Fin 1) _ _
    · change projection σ (coverScalarPower σ n a) = _
      rw [projection_coverScalarPower, ← diagonalUnits_const_eq_scalar]
      congr 1
      funext i
      simp only [a, hc ⟨0, hs⟩ i]
      split <;> simp
    · rw [mem_determinantPowerSubgroup]
      refine ⟨GeneralLinear.determinant (projection σ (⟨1, GeneralLinear.scalar a⟩ : σ.Extension)), ?_⟩
      change _ = GeneralLinear.determinant (projection σ (_ ^ n))
      rw [map_pow, map_pow]
  have he : ∃ a, ¬ P a := by
    by_contra! h
    exact hc fun a b => iff_of_true (h a) (h b)
  let t := Finset.univ.filter fun a => ¬ P a
  have ht : t.Nonempty := he.imp fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  let k := t.min' ht
  have hk : ¬ P k := (Finset.mem_filter.mp (t.min'_mem ht)).2
  have heq (a : Fin s) : P a ↔ a.val < k.val := by
    refine ⟨fun ha => lt_of_not_ge (fun h => hk (hP k a h ha)), fun ha => ?_⟩
    by_contra h
    exact (not_le_of_gt ha) (t.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hk0 : 0 < k.val := by
    by_contra! h0
    exact hc fun a b => by rw [heq, heq]; omega
  let i : Fin (s-1) := ⟨k.val - 1, by omega⟩
  have hi : i.val + 1 = k.val := by dsimp [i]; omega
  refine ⟨kpMaximalJacquetShape s i, kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape s i) 1,
    fun a b => ?_, ?_, ?_, discInduction_maximal σ D hn ε π i hirr hbound⟩
  · rw [kpMaximalJacquetShape, blockIndex_ofPair_eq_iff, hi, heq, heq]
  · rw [projection_maximal_diagonal, hi]
    congr 1
    funext a
    simp only [heq]
  · rw [mem_determinantPowerSubgroup, kpLeviPrefixUniformizerPower, Subgroup.coe_pow,
      map_pow, map_pow]
    exact ⟨_, rfl⟩

end Langlands.KazhdanPatterson
