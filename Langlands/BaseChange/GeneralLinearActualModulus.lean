import Langlands.BaseChange.GeneralLinearActualPoints
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Aubert.GeneralLinearLocalFieldModulusProof
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.GroupScheme.Rational.GeneralLinearStandardBlocksProof
import Langlands.GroupScheme.Rational.GeneralLinearCanonicalPointsProof
import Langlands.Representation.Geometric.BlockShapeCutCounts

/-! # The minimal modulus of `GL_N` at diagonal points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BaseChange

section HaarConj

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The Haar character of an automorphism is unchanged under conjugation by a topological group
isomorphism. -/
theorem mulEquivHaarChar_conj (ψ : H ≃ₜ* K) (φ : H ≃ₜ* H) :
    mulEquivHaarChar (ψ.symm.trans (φ.trans ψ)) = mulEquivHaarChar φ := by
  obtain ⟨C, hCc, hC1⟩ := exists_compact_mem_nhds (1 : H)
  let μK : Measure K := Measure.haar
  let ψm : K ≃ᵐ H := ψ.symm.toHomeomorph.toMeasurableEquiv
  let ν : Measure H := μK.map ψm
  have : ν.IsHaarMeasure := ψ.symm.isHaarMeasure_map μK
  have : ν.Regular := Measure.Regular.map ψ.symm.toHomeomorph
  let X : Set H := φ '' C
  have hpre : φ ⁻¹' X = C := φ.toEquiv.preimage_image C
  have h1 := mulEquivHaarChar_smul_preimage ν (X := X) φ
  have h2 := mulEquivHaarChar_smul_preimage μK (X := ψm ⁻¹' X) (ψ.symm.trans (φ.trans ψ))
  have hpre2 : (ψ.symm.trans (φ.trans ψ)) ⁻¹' (ψm ⁻¹' X) = ψm ⁻¹' (φ ⁻¹' X) := by
    ext y
    change ψ.symm (ψ (φ (ψ.symm y))) ∈ X ↔ φ (ψ.symm y) ∈ X
    rw [ψ.symm_apply_apply]
  rw [hpre2, ← MeasurableEquiv.map_apply ψm, ← MeasurableEquiv.map_apply ψm] at h2
  change mulEquivHaarChar (ψ.symm.trans (φ.trans ψ)) • ν (φ ⁻¹' X) = ν X at h2
  rw [hpre] at h1 h2
  have hpos : ν C ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior ν ⟨1, mem_interior_iff_mem_nhds.mpr hC1⟩).ne'
  have hfin : ν C ≠ ⊤ := hCc.measure_lt_top.ne
  rw [← h1, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul] at h2
  exact_mod_cast (ENNReal.mul_left_inj hpos hfin).mp h2

end HaarConj

section NormalizerTransport

variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]

/-- A topological group isomorphism restricted to corresponding subgroups. -/
def subgroupEquivOfMem (e : G₁ ≃ₜ* G₂) (U₁ : Subgroup G₁) (U₂ : Subgroup G₂)
    (hU : ∀ x, x ∈ U₁ ↔ e x ∈ U₂) : U₁ ≃ₜ* U₂ where
  toFun u := ⟨e u, (hU u).mp u.2⟩
  invFun u := ⟨e.symm u, (hU _).mpr (by simp)⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
@[simp] theorem subgroupEquivOfMem_apply (e : G₁ ≃ₜ* G₂) (U₁ : Subgroup G₁) (U₂ : Subgroup G₂)
    (hU : ∀ x, x ∈ U₁ ↔ e x ∈ U₂) (u : U₁) :
    (subgroupEquivOfMem e U₁ U₂ hU u : G₂) = e u := rfl

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
@[simp] theorem subgroupEquivOfMem_symm_apply (e : G₁ ≃ₜ* G₂) (U₁ : Subgroup G₁)
    (U₂ : Subgroup G₂) (hU : ∀ x, x ∈ U₁ ↔ e x ∈ U₂) (u : U₂) :
    ((subgroupEquivOfMem e U₁ U₂ hU).symm u : G₁) = e.symm u := rfl

attribute [local instance] HaarModulus.subgroupMeasurableSpace HaarModulus.subgroupBorelSpace

/-- The normalizer Haar character is transported by a topological group isomorphism. -/
theorem normalizerCharacter_transport (e : G₁ ≃ₜ* G₂) (U₁ : Subgroup G₁) (U₂ : Subgroup G₂)
    (hU : ∀ x, x ∈ U₁ ↔ e x ∈ U₂) [LocallyCompactSpace U₁] [LocallyCompactSpace U₂]
    (g : Subgroup.normalizer (U₁ : Set G₁)) (hg : e g ∈ Subgroup.normalizer (U₂ : Set G₂)) :
    HaarModulus.normalizerCharacter U₁ g = HaarModulus.normalizerCharacter U₂ ⟨e g, hg⟩ := by
  apply Units.ext
  rw [HaarModulus.normalizerCharacter_apply, HaarModulus.normalizerCharacter_apply]
  let ψ := subgroupEquivOfMem e U₁ U₂ hU
  have hconj : HaarModulus.normalizerConj U₂ ⟨e g, hg⟩ =
      ψ.symm.trans ((HaarModulus.normalizerConj U₁ g).trans ψ) := by
    ext u
    simp [ψ]
  rw [hconj, mulEquivHaarChar_conj]

end NormalizerTransport

namespace GeneralLinearActual

open Langlands.GeneralLinear (BlockShape)

attribute [local instance] isAffine_G isAffineHom_G locallyOfFiniteType_G topology_G
  isTopologicalGroup_G locallyCompactSpace_G

/-- The block shape with `N` blocks of size one. -/
def finestShape (N : ℕ) : BlockShape N := ⟨N, fun _ => 1, fun _ => one_pos, by simp⟩

theorem uncuts_finestShape (N : ℕ) : (finestShape N).uncuts = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [(finestShape N).uncuts_card]
  simp [finestShape]

section Diagonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

theorem normalizedAbs_ofInstances (x : F) :
    (LocalFieldData.ofInstances F).normalizedAbs x =
      LocalField.residueNormalizedAbsoluteValue F x := by
  by_cases hx : x = 0
  · subst hx
    simp [LocalFieldData.normalizedAbs]
  · rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F hx]
    simp only [LocalFieldData.normalizedAbs, hx, ite_false, LocalFieldData.ord, neg_neg]
    rfl

theorem finestShape_index (i : Fin N) (j : Fin 1) : (finestShape N).index i j = i := by
  apply Fin.ext
  have hj : (j : ℕ) = 0 := Fin.val_eq_zero j
  simp only [BlockShape.index, BlockShape.indexEquiv, Function.Embedding.coeFn_mk,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, hj, add_zero]
  simp [finestShape]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem diagonalUnits_mem_finestShape_parabolic (a : Fin N → Fˣ) :
    Langlands.GeneralLinear.Iwasawa.diagonalUnits a ∈ (finestShape N).parabolic F := by
  rw [BlockShape.mem_parabolic_iff]
  intro i j x y hij
  have h1 : (finestShape N).index i x = i := finestShape_index i x
  have h2 : (finestShape N).index j y = j := finestShape_index j y
  change Matrix.diagonal (fun k => (a k : F)) ((finestShape N).index i x)
    ((finestShape N).index j y) = 0
  apply Matrix.diagonal_apply_ne
  rw [h1, h2]
  exact hij.ne'

/-- The block modulus of the finest block shape at a diagonal matrix. -/
theorem leviModulus_finestShape_diagonal (a : Fin N → Fˣ) :
    ((((LocalFieldData.ofInstances F).leviModulus (finestShape N)
        ((finestShape N).leviProjection F
          ⟨_, diagonalUnits_mem_finestShape_parabolic a⟩) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        LocalField.residueNormalizedAbsoluteValue F (a i : F) /
          LocalField.residueNormalizedAbsoluteValue F (a j : F) := by
  rw [LocalFieldData.leviModulus_apply]
  have hblock : ∀ i : Fin (finestShape N).length,
      ((((LocalFieldData.ofInstances F).determinantNorm ((finestShape N).size i)
        ((finestShape N).leviProjection F
          ⟨_, diagonalUnits_mem_finestShape_parabolic a⟩ i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
        LocalField.residueNormalizedAbsoluteValue F (a i : F) := by
    intro i
    rw [LocalFieldData.determinantNorm_coe, normalizedAbs_ofInstances]
    congr 1
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    have hdet1 : ∀ M : Matrix (Fin 1) (Fin 1) F, M.det = M default default :=
      fun M => Matrix.det_unique M
    refine (hdet1 _).trans ?_
    have h1 : (finestShape N).index i (0 : Fin 1) = i := finestShape_index i 0
    change Matrix.diagonal (fun k => (a k : F)) ((finestShape N).index i (0 : Fin 1))
      ((finestShape N).index i (0 : Fin 1)) = _
    rw [h1]
    exact Matrix.diagonal_apply_eq (fun k => (a k : F)) (i : Fin N)
  have hfilter : ∀ i : Fin (finestShape N).length,
      (Finset.univ.filter fun j : Fin (finestShape N).length => i < j) = Finset.Ioi i := by
    intro i
    ext j
    simp
  have key : ((((∏ i : Fin (finestShape N).length, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (LocalFieldData.ofInstances F).determinantNorm ((finestShape N).size i)
          ((finestShape N).leviProjection F ⟨_, diagonalUnits_mem_finestShape_parabolic a⟩ i) ^
          (finestShape N).size j /
        (LocalFieldData.ofInstances F).determinantNorm ((finestShape N).size j)
          ((finestShape N).leviProjection F ⟨_, diagonalUnits_mem_finestShape_parabolic a⟩ j) ^
          (finestShape N).size i : ℝ≥0ˣ) : ℝ≥0) : ℝ)) =
      ∏ i : Fin (finestShape N).length, ∏ j ∈ Finset.Ioi i,
        LocalField.residueNormalizedAbsoluteValue F (a i : F) /
          LocalField.residueNormalizedAbsoluteValue F (a j : F) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfilter i]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hblock i, hblock j]
    simp [finestShape]
  exact key

end Diagonal

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (N : ℕ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem blockSimpleRoots_finestShape :
    GroupScheme.GeneralLinear.blockSimpleRoots F (finestShape N) = ∅ := by
  simp [GroupScheme.GeneralLinear.blockSimpleRoots, uncuts_finestShape]

local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)

attribute [local instance] Langlands.LocalFieldTopology.generalLinear_locallyCompactSpace

variable {F N}
variable {ν : cocharacterLattice
    (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin N)))}
  (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin N) F ν))
include hν

theorem mem_standardUnipotentPoints_iff (x : rationalPoints (G F N)) :
    x ∈ standardUnipotentPoints iD ν ∅ ↔ e F N x ∈ (finestShape N).unipotentSubgroup F := by
  have h : standardUnipotentPoints iD ν ∅ =
      ((finestShape N).unipotentSubgroup F).comap
        (GroupScheme.GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)).toMonoidHom := by
    change (standardUnipotent iD ν ∅).carrier _ = _
    rw [← blockSimpleRoots_finestShape F N,
      GroupScheme.GeneralLinear.standardUnipotent_blockSimpleRoots F ν hν (finestShape N),
      GroupScheme.GeneralLinear.blockShapeUnipotentPoints_eq_comap,
      ← GroupScheme.GeneralLinear.rationalPointsEquiv_toMonoidHom]
  rw [h]
  rfl

theorem mem_standardParabolicPoints_iff (x : rationalPoints (G F N)) :
    x ∈ standardParabolicPoints iD ν ∅ ↔ e F N x ∈ (finestShape N).parabolic F := by
  have h : standardParabolicPoints iD ν ∅ =
      ((finestShape N).parabolic F).comap
        (GroupScheme.GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)).toMonoidHom := by
    change (standardParabolic iD ν ∅).carrier _ = _
    rw [← blockSimpleRoots_finestShape F N,
      GroupScheme.GeneralLinear.standardParabolic_blockSimpleRoots F ν hν (finestShape N),
      GroupScheme.GeneralLinear.blockShapeParabolicPoints_eq_comap,
      ← GroupScheme.GeneralLinear.rationalPointsEquiv_toMonoidHom]
  rw [h]
  rfl

attribute [local instance] HaarModulus.subgroupMeasurableSpace HaarModulus.subgroupBorelSpace

/-- The actual minimal modulus of `GL_N` is the block modulus of the finest block shape. -/
theorem rationalMinimalModulus_eq_leviModulus (p : standardParabolicPoints iD ν ∅) :
    HarishChandraSchwartz.rationalMinimalModulus iD ν p =
      (LocalFieldData.ofInstances F).leviModulus (finestShape N)
        ((finestShape N).leviProjection F
          ⟨e F N p, (mem_standardParabolicPoints_iff hν p).mp p.2⟩) := by
  have hcomp : HaarModulus.closedRestrictCharacter ((finestShape N).unipotentSubgroup F)
      ((finestShape N).isClosed_unipotentSubgroup F) ((finestShape N).parabolic F)
      (finestShape N).generalSemidirectDecomposition.le_normalizer =
      ((LocalFieldData.ofInstances F).leviModulus (finestShape N)).comp
        ((finestShape N).leviProjection F) :=
    Parabolic.localFieldGeneralLinearModulusCompatibility F (LocalFieldData.ofInstances F) N
      (finestShape N)
  rw [← MonoidHom.comp_apply, ← hcomp]
  have hU : IsClosed (standardUnipotentPoints iD ν ∅ : Set (rationalPoints (G F N))) :=
    GroupScheme.isClosed_standardUnipotentPoints iD ν ∅
  have hU' : IsClosed ((finestShape N).unipotentSubgroup F : Set (GeneralLinear N F)) :=
    (finestShape N).isClosed_unipotentSubgroup F
  have : LocallyCompactSpace (standardUnipotentPoints iD ν ∅) := hU.locallyCompactSpace
  have : LocallyCompactSpace ((finestShape N).unipotentSubgroup F) := hU'.locallyCompactSpace
  exact normalizerCharacter_transport (e F N) _ _ (mem_standardUnipotentPoints_iff hν) _ _

end GeneralLinearActual

end Langlands.BaseChange
