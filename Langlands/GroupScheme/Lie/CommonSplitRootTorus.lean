import Langlands.GroupScheme.Absolute.TwoGeometricBorelCommonSplitTorus
import Langlands.GroupScheme.Lie.RootLineBorel
import Langlands.GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Reductive.HighestWeightSubquotient
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Common split root tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] [CharZero k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}

omit [CharZero k] in
private theorem exists_character_of_stableLine {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] {d : ℕ} (ρ : MatrixRepresentation H (Fin d))
    (W : Submodule k (Fin d → k)) (hWdim : Module.finrank k W = 1)
    (hW : ρ.IsStableSubspace W) (htop : ⨆ χ, ρ.characterSpace χ = ⊤) :
    ∃ χ, W ≤ ρ.characterSpace χ := by
  have hle := hW.le_iSup_inf_characterSpace htop
  have hsome : ∃ χ, W ⊓ ρ.characterSpace χ ≠ ⊥ := by
    by_contra! h
    simp only [h, iSup_const] at hle
    have heq : W = ⊥ := le_bot_iff.mp hle
    rw [heq, finrank_bot] at hWdim
    omega
  obtain ⟨χ, hχ⟩ := hsome
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hWdim hx.1 hx0]
  exact ⟨χ, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.2)⟩

omit [CharZero k] in
private theorem mem_weightSpace_of_adjointCharacter (t : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) {x : Additive (lieKernel G k)}
    (ψ : rationalCharacters T.toGrp)
    (h : letI := hT.isAffineHom
      let c := finiteCoordinates G
      c.equiv (CommAlgCat.of (CommRingCat.of k) k) x ∈
        ((adjointRepresentation c).restrict t).characterSpace ψ) :
    x ∈ weightSpace t (rationalCharacters.equivCharacterLattice T ψ) := by
  let := hT.isAffineHom
  let c := finiteCoordinates G
  let ρ := adjointRepresentation c
  let R := CommRingCat.of k
  intro A _ _ g
  let AA := CommAlgCat.of R A
  let f : CommAlgCat.of R k ⟶ AA := CommAlgCat.ofHom (Algebra.ofId R A)
  let xA := lieKernelMapLinear G (Algebra.ofId R A) x
  have hv : c.equiv AA xA = fun i => algebraMap k A (c.equiv (.of R k) x i) :=
    c.naturality f x
  have hc := MatrixRepresentation.characterSpace_affine h AA g
  rw [MatrixRepresentation.affineMatrix_restrict, ← hv,
    ← MatrixRepresentation.affineAction_apply, adjointRepresentation_affineAction] at hc
  apply (c.equiv AA).injective
  rw [LinearEquiv.map_smul]
  exact hc

omit [CharZero k] in
private theorem exists_weight_of_stableLieLine (t : T.toGrp ⟶ G) (hT : IsSplitTorus T.toGrp)
    (W : Submodule k (Additive (lieKernel G k))) (hWdim : Module.finrank k W = 1)
    (hW : let c := finiteCoordinates G
      ((adjointRepresentation c).restrict t).IsStableSubspace
        (W.map (c.equiv (CommAlgCat.of (CommRingCat.of k) k)).toLinearMap)) :
    ∃ α : characterLattice T, W ≤ weightSpace t α := by
  let := hT.isAffineHom
  let c := finiteCoordinates G
  let ρ := (adjointRepresentation c).restrict t
  let e := c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  obtain ⟨ψ, hψ⟩ := exists_character_of_stableLine ρ (W.map e.toLinearMap)
    ((e.finrank_map_eq W).trans hWdim) hW
    (MatrixRepresentation.iSup_characterSpace_eq_top_of_isSplitTorus hT ρ)
  exact ⟨_, fun x hx => mem_weightSpace_of_adjointCharacter t hT ψ (hψ ⟨x, hx, rfl⟩)⟩

/-- A nonzero extremal vector in a semisimple group in characteristic zero
cannot have weight zero for a split maximal torus. -/
theorem not_mem_zeroWeight_of_isExtremal (hG : IsSemisimple G)
    (t : T.toGrp ⟶ G) (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t)
    {x : Additive (lieKernel G k)} (hx0 : x ≠ 0) (hx : Langlands.Lie.IsExtremal k x) :
    x ∉ weightSpace t 0 := by
  classical
  let := hT.isAffineHom
  let : Mono t.hom.hom := ht.2.1.mono_overHom
  intro hxzero
  obtain ⟨c, hc⟩ := hx
  rw [IsRootDatumOf.zeroWeight_eq_torusTangent hG.isConnectedReductive hT ht,
    RelativeRoot.tangentSubmodule_range t] at hxzero
  obtain ⟨v, hv⟩ := hxzero
  let L := Additive (lieKernel G k)
  let C := finiteCoordinates G
  let e := C.equiv (CommAlgCat.of (CommRingCat.of k) k)
  have hz : LinearMap.ker (LieAlgebra.ad k L x : Module.End k L) = ⊤ := by
    apply top_unique
    rw [← (isInternal_weightSpace_of_isSplitTorus k G T hT t).submodule_iSup_eq_top]
    refine iSup_le fun a y hy => ?_
    change ⁅x, y⁆ = 0
    let s : k := (characterValue a v.toMul.val : DualNumber k).snd
    have hxy : ⁅x, y⁆ = s • y := by
      apply e.injective
      rw [map_smul, ← adjointDifferentialLieHom_apply_bracket C, ← hv]
      exact adjointDifferentialFamily_targetMap_of_mem_weightSpace C t hy v.toMul
    have htriple : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = s • (s • (s • y)) := by
      calc
        _ = ⁅x, ⁅x, s • y⁆⁆ := congrArg (fun z => ⁅x, ⁅x, z⁆⁆) hxy
        _ = _ := by simp only [lie_smul, hxy]
    have hyy : s • (s • (s • y)) = 0 := htriple.symm.trans (by
      rw [hc y, lie_smul, lie_self, smul_zero])
    rcases smul_eq_zero.mp hyy with hs | he
    · simp [hxy, hs]
    rcases smul_eq_zero.mp he with hs | he
    · simp [hxy, hs]
    exact hxy.trans he
  have : LieAlgebra.HasTrivialRadical k L := semisimpleLieAlgebraCharZero k G hG
  have hcentral : x ∈ LieAlgebra.center k L := by
    intro y
    have h : y ∈ LinearMap.ker (LieAlgebra.ad k L x : Module.End k L) := by rw [hz]; trivial
    show ⁅y, x⁆ = 0
    have had : ⁅x, y⁆ = 0 := LinearMap.mem_ker.mp h
    rw [← lie_skew y x, had, neg_zero]
  rw [LieAlgebra.center_eq_bot] at hcentral
  exact hx0 ((LieSubmodule.mem_bot _).mp hcentral)

omit [CharZero k] [LocallyOfFiniteType G.X.hom] in
private theorem rootLine_finrank (p : SplitPinning G) (a : p.rootIndex) :
    Module.finrank k (weightSpace p.inclusion (p.rootDatum.root a)) = 1 := by
  have ha : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  obtain ⟨e⟩ := splitRootLieLine k G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
    p.isMaximalTorus (p.rootDatum.root a) ha
  simpa only [Module.finrank_self] using e.finrank_eq.symm

/-- Two nonzero root vectors for possibly different split pinnings with symmetric
Cartan matrices are root vectors for one common split maximal torus. -/
theorem exists_commonSplitRootTorus (hG : IsSemisimple G) (p q : SplitPinning G)
    (hp : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val = p.rootDatum.pairing b.val a.val)
    (hq : ∀ a b : q.base.support, q.rootDatum.pairing a.val b.val = q.rootDatum.pairing b.val a.val)
    (a : p.rootIndex) (b : q.rootIndex) {x y : Additive (lieKernel G k)}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : x ∈ weightSpace p.inclusion (p.rootDatum.root a))
    (hy : y ∈ weightSpace q.inclusion (q.rootDatum.root b)) :
    ∃ (t : p.torus.toGrp ⟶ G) (α β : characterLattice p.torus),
      IsMaximalTorus t ∧ α ∈ roots t ∧ β ∈ roots t ∧
        x ∈ weightSpace t α ∧ y ∈ weightSpace t β := by
  obtain ⟨B, i, f, hi, hfi, hX⟩ := exists_geometricBorel_stabilizes_rootLine p hp a
  obtain ⟨B', i', _, hi', _, hY⟩ := exists_geometricBorel_stabilizes_rootLine q hq b
  obtain ⟨t, f₁, f₂, ht, hf₁, hf₂⟩ := exists_commonSplitMaximalTorus_of_geometricBorels
    p.isConnectedReductive i i' hi hi' p.inclusion p.isMaximalTorus p.isSplitTorus f hfi
  dsimp only at hX hY
  have hX' := hX.restrict f₁
  have hY' := hY.restrict f₂
  rw [MatrixRepresentation.restrict_comp, hf₁] at hX'
  rw [MatrixRepresentation.restrict_comp, hf₂] at hY'
  obtain ⟨α, hα⟩ := exists_weight_of_stableLieLine t p.isSplitTorus _ (rootLine_finrank p a) hX'
  obtain ⟨β, hβ⟩ := exists_weight_of_stableLieLine t p.isSplitTorus _ (rootLine_finrank q b) hY'
  refine ⟨t, α, β, ht, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hα hx, hβ hy⟩
  · rintro rfl
    exact not_mem_zeroWeight_of_isExtremal hG t p.isSplitTorus ht hx0
      (isExtremal_of_rootVector p hp a hx0 hx) (hα hx)
  · intro he
    exact hx0 ((Submodule.mem_bot k).mp (he ▸ hα hx))
  · rintro rfl
    exact not_mem_zeroWeight_of_isExtremal hG t p.isSplitTorus ht hy0
      (isExtremal_of_rootVector q hq b hy0 hy) (hβ hy)
  · intro he
    exact hy0 ((Submodule.mem_bot k).mp (he ▸ hβ hy))

omit [CharZero k] in
/-- A torus weight is an eigenvalue of the tangent vector of any cocharacter. -/
theorem lie_cocharacterLieVector_of_mem_torusWeight (t : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (α : characterLattice T) {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace t α) :
    ⁅cocharacterLieVector (CommGroupScheme.groupHom ν ≫ t), x⁆ =
      (latticePairing T α ν : k) • x := by
  apply lie_cocharacterLieVector_of_mem_weightSpace
  rw [latticePairing_apply, Gm.powerHom_gmEndEquiv]
  intro A _ _ s
  have h := hx A (s ≫ (CommGroupScheme.groupHom ν).hom.hom)
  rw [← characterValue_comp] at h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

/-- The Killing form vanishes between any two torus weights whose sum is nonzero. -/
theorem killingForm_eq_zero_of_weight_sum_ne_zero (t : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) {α β : characterLattice T} {x y : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace t α) (hy : y ∈ weightSpace t β) (hab : α + β ≠ 0) :
    killingForm k (Additive (lieKernel G k)) x y = 0 := by
  obtain ⟨ν, hν⟩ := hT.exists_regular_on_finite {α + β} (Set.finite_singleton _)
    (fun cwt hcwt => (Set.mem_singleton_iff.mp hcwt).symm ▸ hab)
  let H := cocharacterLieVector (CommGroupScheme.groupHom ν ≫ t)
  let L := Additive (lieKernel G k)
  let B := killingForm k L
  have hα : ⁅H, x⁆ = (latticePairing T α ν : k) • x :=
    lie_cocharacterLieVector_of_mem_torusWeight t ν α hx
  have hβ : ⁅H, y⁆ = (latticePairing T β ν : k) • y :=
    lie_cocharacterLieVector_of_mem_torusWeight t ν β hy
  have hi : B ⁅H, x⁆ y = -B x ⁅H, y⁆ := LieModule.traceForm_apply_lie_apply' k L L H x y
  rw [hα, hβ, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hi
  have hprod : (latticePairing T (α + β) ν : k) * B x y = 0 := by
    rw [map_add, LinearMap.add_apply, Int.cast_add, add_mul, hi, neg_add_cancel]
  exact (mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr (hν _ rfl))

/-- A pair of nonzero root vectors in opposite root spaces of a split maximal
torus has nonzero Killing pairing. -/
theorem killingForm_ne_zero_of_opposite_rootVectors (hG : IsSemisimple G)
    (t : T.toGrp ⟶ G) (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t)
    {α β : characterLattice T} {x y : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace t α) (hy : y ∈ weightSpace t β) (hβ : β ∈ roots t)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hab : α + β = 0) :
    killingForm k (Additive (lieKernel G k)) x y ≠ 0 := by
  classical
  let L := Additive (lieKernel G k)
  let B := killingForm k L
  have : FiniteDimensional k L := finiteDimensional_lieKernel G
  have : LieAlgebra.HasTrivialRadical k L := semisimpleLieAlgebraCharZero k G hG
  obtain ⟨e⟩ := splitRootLieLine k G hG.isConnectedReductive T hT t ht β hβ
  have hdim : Module.finrank k (weightSpace t β) = 1 := by
    simpa only [Module.finrank_self] using e.finrank_eq.symm
  have hline := eq_span_singleton_of_mem_of_finrank_eq_one hdim hy hy0
  intro hxy
  have hker : (⊤ : Submodule k L) ≤ LinearMap.ker (B x) := by
    rw [← (isInternal_weightSpace_of_isSplitTorus k G T hT t).submodule_iSup_eq_top]
    refine iSup_le fun cwt z hz => LinearMap.mem_ker.mpr ?_
    by_cases hsum : α + cwt = 0
    · have heq : cwt = β := add_left_cancel (hsum.trans hab.symm)
      subst cwt
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline ▸ hz)
      rw [← ha, map_smul, show B x y = 0 from hxy, smul_zero]
    · exact killingForm_eq_zero_of_weight_sum_ne_zero t hT hx hz hsum
  exact hx0 ((LieAlgebra.IsKilling.killingForm_nondegenerate k L).1 x
    (fun z => LinearMap.mem_ker.mp (hker (Submodule.mem_top : z ∈ (⊤ : Submodule k L)))))

/-- A nonzero bracket of Killing-orthogonal nonzero root vectors for a common
split maximal torus belongs to the root space of the sum. -/
theorem rootVector_lie_of_killingForm_eq_zero (hG : IsSemisimple G)
    (t : T.toGrp ⟶ G) (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t)
    {α β : characterLattice T} {x y : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace t α) (hy : y ∈ weightSpace t β) (hβ : β ∈ roots t)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : ⁅x, y⁆ ≠ 0)
    (hB : killingForm k (Additive (lieKernel G k)) x y = 0) :
    α + β ∈ roots t ∧ ⁅x, y⁆ ∈ weightSpace t (α + β) := by
  have h := lie_mem_weightSpace_add t hx hy
  refine ⟨⟨fun hab => ?_, fun he => hxy ((Submodule.mem_bot k).mp (he ▸ h))⟩, h⟩
  exact killingForm_ne_zero_of_opposite_rootVectors hG t hT ht hx hy hβ hx0 hy0 hab hB

/-- Root vectors of two symmetric split pinnings can be placed in a common
maximal split torus. A nonzero bracket of a Killing-orthogonal pair has root
weight given by the sum in that common torus. -/
def CommonSplitRootTorusStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsSemisimple G →
    ∀ (p q : SplitPinning G),
      (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val = p.rootDatum.pairing b.val a.val) →
      (∀ a b : q.base.support, q.rootDatum.pairing a.val b.val = q.rootDatum.pairing b.val a.val) →
      ∀ (a : p.rootIndex) (b : q.rootIndex) (x y : Additive (lieKernel G k)),
      x ≠ 0 → y ≠ 0 → x ∈ weightSpace p.inclusion (p.rootDatum.root a) →
      y ∈ weightSpace q.inclusion (q.rootDatum.root b) →
      ∃ (t : p.torus.toGrp ⟶ G) (α β : characterLattice p.torus),
        IsMaximalTorus t ∧ α ∈ roots t ∧ β ∈ roots t ∧
        x ∈ weightSpace t α ∧ y ∈ weightSpace t β ∧
        (killingForm k (Additive (lieKernel G k)) x y = 0 → ⁅x, y⁆ ≠ 0 →
          α + β ∈ roots t ∧ ⁅x, y⁆ ∈ weightSpace t (α + β))

theorem commonSplitRootTorus : CommonSplitRootTorusStatement.{u} := by
  intro k _ _ G _ _ hG p q hp hq a b x y hx0 hy0 hx hy
  obtain ⟨t, α, β, ht, hα, hβ, hX, hY⟩ :=
    exists_commonSplitRootTorus hG p q hp hq a b hx0 hy0 hx hy
  exact ⟨t, α, β, ht, hα, hβ, hX, hY, fun hB hxy =>
    rootVector_lie_of_killingForm_eq_zero hG t p.isSplitTorus ht hX hY hβ hx0 hy0 hxy hB⟩

end Langlands.GroupScheme.Lie
