import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonalPinningProof
import Langlands.GroupScheme.Reductive.PinningBaseChange
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Torus.KernelDiagonalizable
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.Covering.Dual.RootPairingEquivFlip
import Langlands.Stabilization.Coefficient.EvenGLFixedProof

/-! # Split general linear groups in the pinned matrix model -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

namespace PinnedDualGroup

section Torus
variable {S : CommGroupScheme (Spec (CommRingCat.of ℂ))} (hS : IsSplitTorus S.toGrp)
    {Y : Type u} [AddCommGroup Y] (e : characterLattice S →ₗ[ℤ] Y)

local notation "Z" => Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- The torus point given by pulling a character of `Y` back along the weight map. -/
def pointOfWeight : (Multiplicative Y →* ℂˣ) →* rationalPoints S.toGrp :=
  (characterLattice.pointCharactersEquiv S hS Z).symm.toMonoidHom.comp
    (MonoidHom.mk' (fun t : Multiplicative Y →* ℂˣ =>
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.toMonoidHom).comp
        (t.comp e.toAddMonoidHom.toMultiplicative)) (by
          intro t t'
          apply MonoidHom.ext
          intro χ
          simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul]))

theorem characterValues_pointOfWeight (t : Multiplicative Y →* ℂˣ) (χ : characterLattice S) :
    characterValues (pointOfWeight hS e t) (.ofAdd χ) = ((t (.ofAdd (e χ)) : ℂˣ) : ℂ) := by
  have h := (characterLattice.pointCharactersEquiv S hS Z).apply_symm_apply
    ((Units.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.toMonoidHom).comp
      (t.comp e.toAddMonoidHom.toMultiplicative))
  have hc := DFunLike.congr_fun h (.ofAdd χ)
  change Gm.pointsEquiv _ Z (pointOfWeight hS e t ≫ (CommGroupScheme.groupHom χ).hom.hom) = _ at hc
  rw [characterValues_eq_affinePointsEquiv]
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (Gm.pointsEquiv _ Z
    (pointOfWeight hS e t ≫ (CommGroupScheme.groupHom χ).hom.hom) : Γ((Z).left, ⊤)) = _
  rw [hc]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _

end Torus

/-- A representative acting by a simple reflection cannot be the identity matrix.
Test its action on the dual point `y ↦ 2 ^ ⟨α, y⟩` at the corresponding coroot. -/
theorem simpleTits_ne_one {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
    {P : SplitPairing F K T I} {b : P.Base} {W : Type w} [Group W] {L : MatrixLGroup W}
    (D : PinnedDualGroup P b L) {i : I} {m : ComplexGL L.n}
    (hm : IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m) :
    m ≠ 1 := by
  rintro rfl
  obtain ⟨_, _, _, h⟩ := hm
  let z := Units.mk0 (2 : ℂ) two_ne_zero
  let t : SplitDual F K T := MonoidHom.mk'
    (fun y => z ^ (P.toLinearMap (P.root i) y.toAdd))
    (fun y y' => by simp only [toAdd_mul, map_add, zpow_add])
  have he := h t
  rw [one_mul, inv_one, mul_one] at he
  have hv := DFunLike.congr_fun (D.torusEmbedding_injective he)
    (Multiplicative.ofAdd (P.coroot i))
  change z ^ (P.toLinearMap (P.root i) (P.coroot i)) =
    z ^ (P.toLinearMap (P.root i) (P.coreflection i (P.coroot i))) at hv
  rw [P.coreflection_apply_self, map_neg, P.root_coroot_two] at hv
  have hh := congrArg Units.val hv
  norm_num [z, Units.val_zpow_eq_zpow_val] at hh

end PinnedDualGroup

namespace PinnedGeneralLinear

open Langlands.GroupScheme.GeneralLinear DiagonalPinning

variable (F : Type u) [Field F] (r : ℕ)

/-- Match diagonal characters over one field with diagonal cocharacters over the other. -/
def coord (K : Type v) [Field K] :=
  (characterCoordEquiv (Fin r) F).trans (cocharacterCoordEquiv (Fin r) K).symm

theorem coord_root (K : Type v) [Field K] (i : {p : Fin r × Fin r // p.1 ≠ p.2}) :
    coord F r K ((rootDatum (Fin r) F).root i) = (rootDatum (Fin r) K).coroot i := by
  apply (cocharacterCoordEquiv (Fin r) K).injective
  rw [coord, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    characterCoordEquiv_rootDatum_root, cocharacterCoordEquiv_rootDatum_coroot]

/-- Duality obtained by identifying the two copies of the standard lattice. -/
def duality : RootPairing.Equiv (rootDatumULift ℂ r) (rootDatumULift F r).flip where
  weightMap := coord ℂ r F
  coweightMap := coord F r ℂ
  indexEquiv := Equiv.ulift.trans Equiv.ulift.symm
  weight_coweight_transpose := by
    ext χ ψ
    change latticePairing _ χ (coord ℂ r F ψ) = latticePairing _ ψ (coord F r ℂ χ)
    simp only [latticePairing_coord, coord, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  root_weightMap := funext fun i => coord_root ℂ r F i.down
  coroot_coweightMap := funext fun i => coord_root F r ℂ i.down
  bijective_weightMap := (coord ℂ r F).bijective
  bijective_coweightMap := (coord F r ℂ).bijective

/-- The product L-group for a split general linear group. -/
def matrixLGroup (W : Type w) [Group W] : MatrixLGroup W where
  n := r
  group := ⊤
  connected := by
    have : ConnectedSpace (ComplexGL r) := Langlands.Stabilization.Coefficient.connectedSpace_GL
    simpa using (isConnected_univ (α := ComplexGL r))

variable (B : (rootDatumULift ℂ r).Base)

/-- The split pinning over `F` for the base dual to `B`. -/
def pinning := splitPinning F r (B.map (duality F r)).flip

/-- The root pairing used for the split extension `F/F`. -/
def pairing := (pinning F r B).baseChangeRootDatum (F := F)

/-- Simple roots of the pulled-back pinning. -/
def base : (pairing F r B).Base := (pinning F r B).baseChangeBase (F := F)

theorem isSplitPairingOf : IsSplitPairingOf (pinning F r B).inclusion (pairing F r B) :=
  ((pinning F r B).baseChange (F := F)).isRootDatum

/-- The duality on the actual base-changed lattices of the diagonal torus. -/
def datum : RootPairing.Equiv (rootDatumULift ℂ r) (pairing F r B).flip :=
  RootPairing.Equiv.comp
    (Langlands.Covering.Dual.rootPairingEquivFlip
      ((pinning F r B).baseChangeRootDatumEquiv (F := F))) (duality F r)

theorem mem_base_iff (a) :
    a ∈ B.support ↔ (datum F r B).indexEquiv a ∈ (base F r B).support := by
  rw [base, SplitPinning.baseChangeBase_support]
  change a ∈ B.support ↔ (duality F r).indexEquiv a ∈ (B.map (duality F r)).flip.support
  rw [RootPairing.Base.flip_support, RootPairing.Base.support_map_eq]
  refine ⟨Finset.mem_image_of_mem _, fun h => ?_⟩
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact (duality F r).indexEquiv.injective he ▸ hi

local notation "G" => groupScheme (Fin r) (CommRingCat.of ℂ)

/-- The defining representation of the complex general linear group. -/
def standard : MatrixRepresentation G (Fin r) := 𝟙 _

theorem standard_surjective : Function.Surjective (standard r).rationalMatrix := by
  intro g
  obtain ⟨x, rfl⟩ := (rationalPointsEquiv r (CommRingCat.of ℂ)).surjective g
  refine ⟨x, Units.ext ?_⟩
  ext i j
  rw [MatrixRepresentation.rationalMatrix_apply_apply, rationalPointsEquiv_apply_apply]
  simp only [standard, Grp.id_hom_hom, Category.comp_id]

variable (W : Type w) [Group W]

/-- The pinned dual of split `GL_r` in its defining representation. -/
def dualGroup : PinnedDualGroup (pairing F r B) (base F r B) (matrixLGroup r W) where
  group := G
  pinning := splitPinning ℂ r B
  rep := standard r
  isClosedSubgroup := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  datum := datum F r B
  mem_base_iff := mem_base_iff F r B
  dual_eq := by
    ext g
    exact ⟨fun _ => standard_surjective r g, fun _ => Subgroup.mem_top _⟩
  torusPoint := PinnedDualGroup.pointOfWeight (splitPinning ℂ r B).isSplitTorus
    (datum F r B).weightMap
  characterValues_torusPoint :=
    PinnedDualGroup.characterValues_pointOfWeight (splitPinning ℂ r B).isSplitTorus
      (datum F r B).weightMap

variable [TopologicalSpace W]

/-- The identity section of the product acts by pinned automorphisms with Weyl element one. -/
theorem isPinnedWeilSection (q : W →ₜ* (F ≃ₐ[F] F)) :
    IsPinnedWeilSection (pairing F r B) (base F r B) (matrixLGroup r W) q
      (dualGroup F r B W) (fun _ => 1) where
  mem := fun _ => Subgroup.mem_top _
  map_mul := fun _ _ => (one_mul _).symm
  locallyConstant := IsLocallyConstant.const _
  pinned := by
    intro w
    refine ⟨SplitPinning.Iso.refl _, fun g => ?_, 1, fun χ => ?_⟩
    · simp only [one_mul, inv_one, mul_one]
      congr 1
    · have hw : q w = 1 := by
        ext x
        exact (q w).commutes x
      rw [hw, inv_one, map_one, inv_one]
      have hc : (characterLattice.congr (Iso.refl (dualGroup F r B W).pinning.torus)).symm χ =
          χ := by
        rw [characterLattice.congr_symm_apply, Iso.refl_hom, Category.id_comp]
      exact congrArg (datum F r B).weightMap hc

/-! ### Semisimple rank one -/

/-- The ordered pair for the positive root of `GL₂`. -/
def positive : ULift.{u} {p : Fin 2 × Fin 2 // p.1 ≠ p.2} :=
  ⟨⟨(0, 1), by decide⟩⟩

/-- Use the positive root `e₀ - e₁` on the complex side. -/
def rankOneBase : (rootDatumULift ℂ 2).Base := (exists_base ℂ 2).choose

theorem rankOneBase_support : rankOneBase.support = {positive} := by
  have h : ∀ a ∈ rankOneBase.support, a = positive := by
    intro a ha
    have hadj := (exists_base ℂ 2).choose_spec a ha
    apply ULift.ext
    apply Subtype.ext
    apply Prod.ext
    · change a.down.val.1 = 0
      apply Fin.ext
      omega
    · change a.down.val.2 = 1
      apply Fin.ext
      omega
  have : Nonempty (ULift.{0} {p : Fin 2 × Fin 2 // p.1 ≠ p.2}) := ⟨positive⟩
  obtain ⟨a, ha⟩ := rankOneBase.support_nonempty
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h a ha ▸ ha, h⟩

theorem rankOne_support : (base F 2 rankOneBase).support = {positive} := by
  rw [base, SplitPinning.baseChangeBase_support]
  change (rankOneBase.map (duality F 2)).flip.support = {positive}
  rw [RootPairing.Base.flip_support, RootPairing.Base.support_map_eq, rankOneBase_support,
    Finset.image_singleton]
  rfl

omit [TopologicalSpace W] in
theorem rankOne_root_ne_one :
    (dualGroup F 2 rankOneBase W).rootEmbedding positive (Multiplicative.ofAdd 1) ≠ 1 := by
  have hi : positive ∈ (base F 2 rankOneBase).support := by
    rw [rankOne_support]
    exact Finset.mem_singleton_self _
  intro h
  rw [← map_one ((dualGroup F 2 rankOneBase W).rootEmbedding positive)] at h
  have he := (dualGroup F 2 rankOneBase W).rootEmbedding_injective hi h
  exact one_ne_zero (α := ℂ) (congrArg Multiplicative.toAdd he)

/-- The pinned product model for split `GL₂` with one simple root and a nonidentity
simple Tits matrix. -/
def RankOneStatement : Prop :=
  ∀ (F : Type u) [Field F] (W : Type w) [Group W] [TopologicalSpace W]
    (q : W →ₜ* (F ≃ₐ[F] F)),
    let D := dualGroup F 2 rankOneBase W
    let P := pairing F 2 rankOneBase
    let b := base F 2 rankOneBase
    let L := matrixLGroup 2 W
    IsPinnedRealization P b q L D.torusEmbedding D.rootEmbedding (fun _ => 1) ∧
    b.support = {positive} ∧
    D.rootEmbedding positive (Multiplicative.ofAdd 1) ≠ 1 ∧
    ∃! m, IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding positive m ∧ m ≠ 1

/-- Specialize the geometric inputs to the genuine split `GL₂` pair. -/
theorem rankOne_of_inputs
    (hC : PinnedDualGroup.CentralizerStatement.{u, u, w})
    (hR : PinnedDualGroup.RootsStatement.{u, u, w})
    (hE : PinnedDualGroup.SimpleTitsExistsStatement.{u, u, w})
    (hU : PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, w})
    (hB : PinnedDualGroup.BraidStatement.{u, u, w})
    (hT : PinnedDualGroup.ContinuityStatement.{u, u, w})
    (hW : PinnedDualGroup.WeilSectionStatement.{u, u, w}) :
    RankOneStatement.{u,w} := by
  intro F _ W _ _ q
  let D := dualGroup F 2 rankOneBase W
  have hD := PinnedDualGroup.isPinnedRealization hC hR hE hU hB hT hW D
    (isPinnedWeilSection F 2 rankOneBase W q)
  refine ⟨hD, rankOne_support F, rankOne_root_ne_one F W, ?_⟩
  have hi : positive ∈ (base F 2 rankOneBase).support := by
    rw [rankOne_support]
    exact Finset.mem_singleton_self _
  obtain ⟨m, hm, hu⟩ := hD.simple.1 _ hi
  exact ⟨m, ⟨hm, D.simpleTits_ne_one hm⟩, fun m' hm' => hu m' hm'.1⟩

end PinnedGeneralLinear
end Langlands.Endoscopy.Cover
