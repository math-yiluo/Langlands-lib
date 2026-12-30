import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus
import Langlands.Geometry.Building.TorusFiltration.InducedLieCharacterDepth
import Langlands.Geometry.Building.TorusFiltration.LieFiltrationProof
import Langlands.Geometry.Building.TorusFiltration.TameDegree
import Langlands.Geometry.Building.DepthZero.GeneralLinear.CentralizerZero
import Langlands.Geometry.Building.KPLieWeightProjection
import Langlands.GroupScheme.Torus.ToralCoordinates
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # Character bounds for the Lie filtration of a split centralizer -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable
open Langlands.LocalField Langlands.BruhatTits.IntegralModels.InducedTorusShallow
open scoped CategoryTheory.MonObj NNReal ValuativeRel Pointwise

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance high] GenericLie.instIsScalarTower

section Coordinates

variable (A : Type u) {k : Type u} [Field k]
  (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffineHom T.toGrp.X.hom]

/-- The differentials of all rational characters on the generic Lie algebra. -/
def toralLieCoordinates : GenericLie A T.toGrp →ₗ[k] (characterLattice T →+ k) :=
  (ToralCoordinates.toralCoord T).comp (GenericLie.equiv A T.toGrp).toLinearMap

variable (L : Type u) [Field L] [Algebra k L]

omit [IsAffineHom T.toGrp.X.hom] in
theorem characterValue_snd_kernelFieldExtension (ξ : lieKernel T.toGrp k) (χ : characterLattice T) :
    (Lie.characterValue (characterLattice.baseChange (algebraBaseMap k L) T χ)
      (Lie.kernelFieldExtension (K := L) T.toGrp ξ).val : DualNumber L).snd =
    algebraMap k L (Lie.characterValue χ ξ.val : DualNumber k).snd := by
  have h : Lie.kernelBaseChangeEquiv k L T.toGrp L
      (Lie.kernelFieldExtension (K := L) T.toGrp ξ) = lieKernelMap T.toGrp (Algebra.ofId k L) ξ :=
    (Lie.kernelBaseChangeEquiv k L T.toGrp L).apply_symm_apply _
  rw [Lie.characterValue_baseChange]
  change (Lie.characterValue χ (Lie.kernelBaseChangeEquiv k L T.toGrp L _).val : DualNumber L).snd = _
  rw [h, lieKernelMap_val, CocharacterDatum.characterValue_affineMap]
  rfl

end Coordinates

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

section Unramified

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]

private theorem mem_minimalCongruentLie_split_pos (hT : IsSplitTorus T.toGrp)
    {s : ℝ≥0} (hs : 0 < s) (X : GenericLie O T.toGrp) :
    X ∈ minimalCongruentLie F T hT.isTorus s ↔
      ∀ χ, ((s : ℝ) : WithTop ℝ) ≤ ν (algebraMap K Ω (toralLieCoordinates O T X χ)) := by
  have hI := GeneralLinearParahoric.isInducedTorus_of_isSplitTorus T hT
  have he (χ : characterLattice T) :
      (Lie.characterValue (characterLattice.baseChange (baseMap K Ω) T χ)
        (torusGeometricTangent F T X).toMul.val : DualNumber Ω).snd =
        algebraMap K Ω (toralLieCoordinates O T X χ) :=
    characterValue_snd_kernelFieldExtension T Ω (GenericLie.equiv O T.toGrp X).toMul χ
  constructor
  · intro hX χ
    rw [← he]
    exact tangentCharacter_depth_of_mem_minimalCongruentLie F T hI hs hX _
  · intro hb
    suffices X - 0 ∈ minimalCongruentLie F T hI.isTorus s by rwa [sub_zero] at this
    apply sub_mem_minimalCongruentLie_of_induced_characterRelation F T hI hs 1 X 0 _
      (torusMoyPrasadCharacterRelation_one_of_mem F T hI hs (Submodule.zero_mem _))
    intro ψ
    obtain ⟨χ, rfl⟩ := (hT.characterLattice_baseChange_bijective (baseMap K Ω) T).surjective ψ
    have h1 : torusGeometricPoint F T 1 = 1 := by
      unfold torusGeometricPoint
      rw [map_one, map_one]
    rw [h1, CocharacterDatum.characterValue_one, Units.val_one, sub_self, zero_sub,
      AddValuation.map_neg, he]
    exact hb χ

/-- Split tori over the maximal unramified extension, including depth zero. -/
theorem mem_minimalCongruentLie_split (hT : IsSplitTorus T.toGrp) (s : ℝ≥0)
    (X : GenericLie O T.toGrp) :
    X ∈ minimalCongruentLie F T hT.isTorus s ↔
      ∀ χ, ((s : ℝ) : WithTop ℝ) ≤ ν (algebraMap K Ω (toralLieCoordinates O T X χ)) := by
  let π := baseUniformizer F
  have hπ : algebraMap O K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 (baseUniformizer_ne_zero F)
  have hm : X ∈ minimalCongruentLie F T hT.isTorus s ↔
      π • X ∈ minimalCongruentLie F T hT.isTorus (s + 1) := by
    rw [← (minimalCongruentLieFiltration F T hT.isTorus).2.2 s,
      maximalIdeal_eq_span_depthUniformizer, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun hx => ⟨X, hx, rfl⟩, ?_⟩
    rintro ⟨Y, hY, he⟩
    have he' : (algebraMap O K π) • Y = (algebraMap O K π) • X := by
      rw [algebraMap_smul, algebraMap_smul]; exact he
    rwa [← smul_right_injective _ hπ he']
  rw [hm, mem_minimalCongruentLie_split_pos F T hT (by positivity), GenericLie.smul_def,
    map_smul]
  refine forall_congr' fun χ => ?_
  change (((s + 1 : ℝ≥0) : ℝ) : WithTop ℝ) ≤ ν (algebraMap K Ω
    (algebraMap O K π * toralLieCoordinates O T X χ)) ↔ _
  rw [map_mul, AddValuation.map_mul, show ν (algebraMap K Ω (algebraMap O K π)) = 1 from
    baseUniformizer_value F, NNReal.coe_add, NNReal.coe_one, WithTop.coe_add, WithTop.coe_one,
    add_comm _ (1 : WithTop ℝ), WithTop.add_le_add_iff_left (by simp : (1 : WithTop ℝ) ≠ ⊤)]

end Unramified

section Base

variable (S : CommGroupScheme (Spec (CommRingCat.of F)))
  [IsAffine S.X.left] [IsAffine (torusUnramifiedBaseChange F S).X.left]

/-- On a split torus over the local field, membership in the descended lattice
is equivalent to lower bounds on the valuations of rational character differentials. -/
theorem mem_minimalCongruentBaseLie_split (hS : IsSplitTorus S.toGrp)
    (s : ℝ≥0) (X : GenericLie 𝒪[F] S.toGrp) :
    X ∈ minimalCongruentBaseLie F S hS.isTorus s ↔
    ∀ χ, ((s : ℝ) : WithTop ℝ) ≤
      algebraicExtensionAddValuation F F (toralLieCoordinates 𝒪[F] S X χ) := by
  have hK : IsSplitTorus (torusUnramifiedBaseChange F S).toGrp :=
    hS.baseChange (baseMap F K)
  rw [mem_minimalCongruentBaseLie, mem_minimalCongruentLie_split F _ hK]
  have hs := (hS.characterLattice_baseChange_bijective (baseMap F K) S).surjective
  rw [hs.forall]
  refine forall_congr' fun χ => ?_
  have he : toralLieCoordinates O (torusUnramifiedBaseChange F S) (torusBaseChangeLie F S X)
      (characterLattice.baseChange (baseMap F K) S χ) =
      algebraMap F K (toralLieCoordinates 𝒪[F] S X χ) :=
    characterValue_snd_kernelFieldExtension S K (GenericLie.equiv 𝒪[F] S.toGrp X).toMul χ
  rw [he, ← IsScalarTower.algebraMap_apply F K Ω]
  exact iff_of_eq (congrArg (fun a => ((s : ℝ) : WithTop ℝ) ≤ a)
    (algebraicExtensionAddValuation_algHom F F Ω (Algebra.ofId F Ω) _))

end Base

namespace ParahoricBuildingData

variable {F} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)
  (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
  (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)

local notation "R" => 𝒪[F]
local notation "L" => P.lieFiltrationData hZ hU hOrder hP

private theorem mem_centralizerLieImage_map (hT : IsSplitTorus P.centralizer.Z)
    (s : ℝ≥0) (X : GenericLie R P.centralizer.Z) :
    GenericLie.map R P.centralizer.j X ∈ (L).centralizerLieImage s ↔
      ∀ χ, ((s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F F
        (toralLieCoordinates R (P.centralizerCommGroup hT.isTorus) X χ) := by
  have hm : Mono P.centralizer.j.hom.hom := P.centralizer.isRepresentedBy.1
  have hi : Function.Injective (GenericLie.map R P.centralizer.j) := by
    intro Y Y' e
    rw [GenericLie.map_apply, GenericLie.map_apply] at e
    exact (GenericLie.equiv R _).injective (Lie.targetMapLinear_injective P.centralizer.j F
      ((GenericLie.equiv R G).symm.injective e))
  refine Iff.trans (b := X ∈ (L).centralizerLie s) ?_ ?_
  · constructor
    · rintro ⟨Y, hY, he⟩
      rwa [← hi he]
    · exact fun hX => Submodule.mem_map_of_mem hX
  change X ∈ (P.centralizerModelLie hZ s).toAddSubgroup ↔ _
  rw [P.centralizerModelLie_eq_baseLie hT.isTorus IntegralModel.lieLatticeDescent]
  exact mem_minimalCongruentBaseLie_split F (P.centralizerCommGroup hT.isTorus) hT s X

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]

/-- A split maximal torus aligned with the apartment can be used to test the
centralizer component directly in its own character coordinates. -/
theorem mem_centralizerLieImage_of_split (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (e : T.toGrp ≅ P.S.toGrp) (he : e.hom ≫ P.i = i)
    (s : ℝ≥0) (X : GenericLie R T.toGrp) :
    GenericLie.map R i X ∈ (L).centralizerLieImage s ↔
      ∀ χ, ((s : ℝ) : WithTop ℝ) ≤
        algebraicExtensionAddValuation F F (toralLieCoordinates R T X χ) := by
  have hmax := (IsMaximalTorus.iso_comp_iff e P.i).mp (he.symm ▸ hi)
  have hrep : (torusCentralizer P.i).IsRepresentedBy P.i :=
    ⟨P.isMaximalSplitTorus.isSplitSubtorus.2.mono_overHom,
      (maximalTorusCentralizer F G P.isConnectedReductive P.S P.i hmax).symm⟩
  let q := e ≪≫ hrep.isoOfIsRepresentedBy P.centralizer.isRepresentedBy
  have hq : q.hom ≫ P.centralizer.j = i := by
    rw [Iso.trans_hom, Category.assoc,
      hrep.isoOfIsRepresentedBy_hom_comp P.centralizer.isRepresentedBy, he]
  have hz : IsSplitTorus P.centralizer.Z := P.isMaximalSplitTorus.isSplitSubtorus.1.of_iso
    (hrep.isoOfIsRepresentedBy P.centralizer.isRepresentedBy).symm
  let u : T ≅ P.centralizerCommGroup hz.isTorus := CommGroupScheme.isoOfGroupIso q
  rw [← hq, GenericLie.map_comp, P.mem_centralizerLieImage_map hZ hU hOrder hP hz]
  have hc (χ : characterLattice (P.centralizerCommGroup hz.isTorus)) :
      toralLieCoordinates R (P.centralizerCommGroup hz.isTorus) (GenericLie.map R q.hom X) χ =
      toralLieCoordinates R T X (u.hom ≫ χ) :=
    ToralCoordinates.toralCoord_targetMapLinear u.hom (GenericLie.equiv R T.toGrp X) χ
  constructor
  · intro h χ
    have h' := h (u.inv ≫ χ)
    rwa [hc, Iso.hom_inv_id_assoc] at h'
  · intro h χ
    rw [hc]
    exact h _

open LieFiltrationData

/-- Real-depth centralizer test after conjugating a maximal split torus to
the apartment torus. The factor `π ^ indexShift r` is the one used to test
all weight components in `mem_lieFiltrationReal_iff_components`. -/
theorem mem_centralizerLieImage_adjoint_iff (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (g : rationalPoints G) (e : T.toGrp ≅ P.S.toGrp)
    (he : e.hom ≫ P.i = i ≫ (G.innerIso g).hom) {π : R}
    (hπ : algebraicExtensionAddValuation F F (π : F) = 1)
    (r : ℝ) (X : GenericLie R T.toGrp) :
    (π ^ indexShift r) • GenericLie.adjoint R g (GenericLie.map R i X) ∈
        (L).centralizerLieImage (shiftedIndex r) ↔
      ∀ χ, (r : WithTop ℝ) ≤
        algebraicExtensionAddValuation F F (toralLieCoordinates R T X χ) := by
  have hm : GenericLie.adjoint R g (GenericLie.map R i X) =
      GenericLie.map R (i ≫ (G.innerIso g).hom) X := by
    rw [GenericLie.map_comp, GenericLie.adjoint_apply, GenericLie.map_apply R (G.innerIso g).hom,
      Lie.targetMapLinear_innerIso, constantPoint_eq_sectionsCoeffEquiv]
  rw [hm, ← map_smul, P.mem_centralizerLieImage_of_split hZ hU hOrder hP _
    (hi.comp_iso (G.innerIso g)) e he, GenericLie.smul_def, map_smul]
  refine forall_congr' fun χ => ?_
  change ((r + indexShift r : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F F
    (algebraMap R F (π ^ indexShift r) * toralLieCoordinates R T X χ) ↔ _
  change algebraicExtensionAddValuation F F (algebraMap R F π) = 1 at hπ
  rw [map_pow, AddValuation.map_mul, AddValuation.map_pow, hπ, ← WithTop.coe_one,
    ← WithTop.coe_nsmul, nsmul_one, WithTop.coe_add, add_comm (r : WithTop ℝ),
    WithTop.add_le_add_iff_left WithTop.coe_ne_top]

end ParahoricBuildingData
end Langlands.Geometry.Building
