import Langlands.Geometry.Building.TameDescent.FixedPointLieLattice
import Langlands.Geometry.Building.TameDescent.FixedPointModel
import Langlands.Geometry.Building.TameDescent.WeilRestrictionGaloisFixedPointsProof
import Langlands.GroupScheme.IntegralModel.AffineWeilLieLattice
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension

/-! # Lie lattice reflection through tame cyclic extensions

For a finite tame cyclic extension `E` of the maximal unramified extension `K` of a
local field, the Lie lattice of a smooth model of `G` over `𝒪_K` is recovered from that
of a smooth model of `G_E` whose integral points are Galois stable and pull back to the
integral points of the first model. The proof passes through the affine Weil restriction
`R_{E/K}(G_E)`, whose Galois fixed points are represented by the Weil unit
`G → R_{E/K}(G_E)`, and through the restriction of the model of `G_E` to `𝒪_K`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open Langlands.TraceFormula.AdelicGroupAutomorphism

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.MaximalUnramified

section Unit

variable (k E : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The Weil restriction `R_{E/k}(G_E)` is affine over `k`. -/
theorem isAffineHom_weilGroup : IsAffineHom (weilGroup k E G).X.hom := by
  have : IsAffine (weilGroup k E G).X.left :=
    Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k E
      (AffineWeil.unitBaseChange k E G).X
  exact isAffineHom_of_isAffine _

/-- Fixed-point descent data for the Weil unit: the preimage of `Y` in
`R_{E/k}(G_E)(k)` pulls back along the unit to the preimage of `Y` under
extension of coefficients. -/
theorem comap_unit_comap_rationalPointsEquiv
    (Y : Subgroup (rationalPoints (baseChanged k E G))) :
    (Y.comap (AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).toMonoidHom).comap
        (rationalPoints.map (AffineWeil.unit k E G)) =
      Y.comap (rationalExtend k E G) := by
  ext g
  exact (congrArg (· ∈ Y) (WeilGaloisFixedPoints.rationalPointsEquiv_unit k E G g)).to_iff

/-- Coefficient conjugation on `G(E)` corresponds to the Galois action on the Weil
restriction, so conjugation-stable subgroups of `G(E)` give stable subgroups. -/
theorem map_unitGaloisAut_comap_rationalPointsEquiv
    (Y : Subgroup (rationalPoints (baseChanged k E G))) (σ : E ≃ₐ[k] E)
    (hstable : Y.map (rationalConjugate k E G σ).toMonoidHom = Y) :
    (Y.comap (AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).toMonoidHom).map
        (rationalPoints.map (unitGaloisAutHom k E G σ).asIso.hom) =
      Y.comap (AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).toMonoidHom := by
  have hσ (y : rationalPoints (weilGroup k E G)) :
      AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)
          (rationalPoints.map (unitGaloisAutHom k E G σ).asIso.hom y) =
        rationalConjugate k E G σ
          (AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G) y) :=
    WeilGaloisFixedPoints.rationalPointsEquiv_unitGaloisAction k E G σ y
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    change AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G) _ ∈ Y
    rw [hσ, ← hstable]
    exact Subgroup.mem_map_of_mem _ hy
  · intro g hg
    have hg' : AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G) g ∈
        Y.map (rationalConjugate k E G σ).toMonoidHom := by
      rw [hstable]
      exact hg
    obtain ⟨z, hz, hz'⟩ := hg'
    refine ⟨(AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).symm z, ?_,
      (AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).injective ?_⟩
    · change AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)
        ((AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).symm z) ∈ Y
      rw [MulEquiv.apply_symm_apply]
      exact hz
    · rw [hσ, MulEquiv.apply_symm_apply]
      exact hz'

variable [IsGalois k E]

/-- The Weil unit `G → R_{E/k}(G_E)` represents the fixed points of coefficient
conjugation on the Weil restriction. -/
theorem isFixedPointRepresentation_unit :
    IsFixedPointRepresentation (unitGaloisAutHom k E G) (AffineWeil.unit k E G) := by
  have h1 := AffineWeil.isClosedImmersion_unit_of_field k E G
  have h2 : IsPreimmersion (AffineWeil.unit k E G).hom.hom.left :=
    (IsClosedImmersion.iff_isPreimmersion.mp h1).1
  have h3 : Mono (AffineWeil.unit k E G).hom.hom.left :=
    @SurjectiveOnStalks.mono_of_injective _ _ _ h2.toSurjectiveOnStalks
      (@IsPreimmersion.isEmbedding _ _ _ h2).injective
  refine ⟨Over.mono_of_mono_left (hk := h3) _, fun T h => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩ σ
    change (y ≫ (AffineWeil.unit k E G).hom.hom) ≫
      (AffineWeil.unitGaloisAction k E G σ).hom.hom = _
    rw [Category.assoc, WeilGaloisFixedPoints.unit_comp_unitGaloisAction]
  · exact WeilGaloisFixedPoints.exists_lift k E G T h

end Unit

section Model

variable (A k S E : Type u) [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]
  [CommRing S] [IsDomain S] [Field E] [Algebra S E] [IsFractionRing S E]
  [Algebra A S] [Algebra A E] [Algebra k E] [IsScalarTower A S E] [IsScalarTower A k E]
  [Module.Finite A S] [Module.Projective A S] [FiniteDimensional k E]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (N : IntegralModel S E (AffineWeil.unitBaseChange k E G)) [Smooth N.group.X.hom]

/-- The canonical restricted model of `R_{E/k}(G_E)` over `A`, obtained by restricting
the model `N` of `G_E` over `S`, viewed as a model of the Weil group. -/
abbrev weilModel : IntegralModel A k (weilGroup k E G) :=
  IntegralModel.AffineWeilGeneric.model A k S E N

theorem weilModel_isSmooth : (weilModel A k S E G N).IsSmooth :=
  IntegralModel.AffineWeilGeneric.model_isSmooth A k S E N

/-- The integral points of the restricted model are the points of the Weil
restriction whose `E`-rational point is integral for `N`. -/
theorem weilModel_integralPoints :
    (weilModel A k S E G N).integralPoints =
      N.integralPoints.comap
        (AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G)).toMonoidHom := by
  rw [IntegralModel.AffineWeilGeneric.model_integralPoints_comap]
  ext g
  change IntegralModel.AffineWeilGeneric.genericSectionsEquiv A k S E
      (G := AffineWeil.unitBaseChange k E G) g ∈ N.integralPoints ↔
    AffineWeil.rationalPointsEquiv k E (AffineWeil.unitBaseChange k E G) g ∈ N.integralPoints
  simp only [IntegralModel.AffineWeilGeneric.genericSectionsEquiv, AffineWeil.sectionsEquiv,
    AffineWeil.rationalPointsEquiv, MulEquiv.trans_apply]
  rfl

/-- If the integral points of `N` are stable under coefficient conjugation, the integral
points of the restricted model are stable under the Galois action on the Weil
restriction. -/
theorem weilModel_stable
    (hstable : ∀ σ : E ≃ₐ[k] E,
      N.integralPoints.map (rationalConjugate k E G σ).toMonoidHom = N.integralPoints)
    (σ : E ≃ₐ[k] E) :
    (weilModel A k S E G N).integralPoints.map
        (rationalPoints.map (unitGaloisAutHom k E G σ).asIso.hom) =
      (weilModel A k S E G N).integralPoints := by
  rw [weilModel_integralPoints]
  exact map_unitGaloisAut_comap_rationalPointsEquiv k E G N.integralPoints σ (hstable σ)

/-- The integral points of the restricted model pull back along the Weil unit to the
points of `G(k)` whose image in `G(E)` is integral for `N`. -/
theorem weilModel_comap_unit (P : Subgroup (rationalPoints G))
    (hpoints : N.integralPoints.comap (rationalExtend k E G) = P) :
    P = (weilModel A k S E G N).integralPoints.comap
      (rationalPoints.map (AffineWeil.unit k E G)) := by
  rw [weilModel_integralPoints, comap_unit_comap_rationalPointsEquiv, hpoints]

/-- On the restricted model, the differential of the Weil unit is extension of
tangent coefficients. -/
theorem mem_weilModel_lieLattice_unit_iff [IsAffineHom G.X.hom]
    [h : IsAffineHom (weilGroup k E G).X.hom] (X : GenericLie A G) :
    @GenericLie.map A k _ _ _ G _ (weilGroup k E G) h (AffineWeil.unit k E G) X ∈
        (weilModel A k S E G N).lieLattice ↔
      GenericLie.baseChangeMap A S E G X ∈ N.lieLattice := by
  refine (IntegralModel.AffineWeilGeneric.mem_lieLattice_iff_dualNumberKernelEquiv
    A k S E N (@GenericLie.map A k _ _ _ G _ (weilGroup k E G) h
      (AffineWeil.unit k E G) X)).trans ?_
  rw [GenericLie.baseChangeMap_apply, ← AffineWeil.dualNumberKernelEquiv_target_unit k E G]
  exact Iff.rfl

end Model

section LieLattice

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (E S : Type u) [Field E] [CommRing S] [IsDomain S] [Algebra S E] [IsFractionRing S E]
  [Algebra (inertiaFixedField F) E] [Algebra (fixedFieldIntegers F) S]
  [Algebra (fixedFieldIntegers F) E]
  [IsScalarTower (fixedFieldIntegers F) (inertiaFixedField F) E]
  [IsScalarTower (fixedFieldIntegers F) S E]
  [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E]
  [IsCyclic (E ≃ₐ[inertiaFixedField F] E)]
  [Module.Finite (fixedFieldIntegers F) S] [Module.Projective (fixedFieldIntegers F) S]
  (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [IsGalois (inertiaFixedField F) E] [IsCyclic (E ≃ₐ[inertiaFixedField F] E)]
  [IsAffineHom G.X.hom] in
/-- The Weil unit and the restricted model give fixed-point descent data. -/
private theorem isFixedPointDescent_weilModel [IsAffine G.X.left]
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
    (N : IntegralModel S E (AffineWeil.unitBaseChange (inertiaFixedField F) E G))
    [Smooth N.group.X.hom]
    (hpoints : N.integralPoints.comap (rationalExtend (inertiaFixedField F) E G) =
      M.integralPoints)
    (hstable : ∀ σ : E ≃ₐ[inertiaFixedField F] E,
      N.integralPoints.map (rationalConjugate (inertiaFixedField F) E G σ).toMonoidHom =
        N.integralPoints) :
    IsFixedPointDescent F (unitGaloisAutHom (inertiaFixedField F) E G)
      (AffineWeil.unit (inertiaFixedField F) E G) M.integralPoints
      (weilModel (fixedFieldIntegers F) (inertiaFixedField F) S E G N).integralPoints := by
  have h1 := weilModel_stable (fixedFieldIntegers F) (inertiaFixedField F) S E G N hstable
  have h2 := weilModel_comap_unit (fixedFieldIntegers F) (inertiaFixedField F) S E G N
    M.integralPoints hpoints
  exact ⟨h1, h2⟩

omit [IsAffineHom G.X.hom] in
/-- In tame cyclic extensions, the restricted model gives a fixed-point model. -/
private theorem hasFixedPointModel_weilModel [IsAffine G.X.left]
    (htame : ¬ ringChar 𝓀[F] ∣ Nat.card (E ≃ₐ[inertiaFixedField F] E))
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
    (N : IntegralModel S E (AffineWeil.unitBaseChange (inertiaFixedField F) E G))
    [Smooth N.group.X.hom]
    (hpoints : N.integralPoints.comap (rationalExtend (inertiaFixedField F) E G) =
      M.integralPoints)
    (hstable : ∀ σ : E ≃ₐ[inertiaFixedField F] E,
      N.integralPoints.map (rationalConjugate (inertiaFixedField F) E G σ).toMonoidHom =
        N.integralPoints) :
    HasFixedPointModel F (unitGaloisAutHom (inertiaFixedField F) E G)
      (AffineWeil.unit (inertiaFixedField F) E G) M.integralPoints
      (weilModel (fixedFieldIntegers F) (inertiaFixedField F) S E G N).integralPoints :=
  stableSubgroupFixedModel F G (weilGroup (inertiaFixedField F) E G)
    (E ≃ₐ[inertiaFixedField F] E) htame (unitGaloisAutHom (inertiaFixedField F) E G)
    (AffineWeil.unit (inertiaFixedField F) E G)
    (isFixedPointRepresentation_unit (inertiaFixedField F) E G) M.integralPoints _
    (isFixedPointDescent_weilModel F E S G M N hpoints hstable)
    ⟨_, weilModel_isSmooth (fixedFieldIntegers F) (inertiaFixedField F) S E G N, rfl⟩

/-- In a tame cyclic extension, exact reflection and Galois stability of the
integral subgroups imply exact reflection of the Lie lattices. -/
theorem mem_lieLattice_iff_of_tame_pointReflection
    (htame : ¬ ringChar 𝓀[F] ∣ Nat.card (E ≃ₐ[inertiaFixedField F] E))
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
    (N : IntegralModel S E (AffineWeil.unitBaseChange (inertiaFixedField F) E G))
    (hM : M.IsSmooth) (hN : N.IsSmooth)
    (hpoints : N.integralPoints.comap (rationalExtend (inertiaFixedField F) E G) =
      M.integralPoints)
    (hstable : ∀ σ : E ≃ₐ[inertiaFixedField F] E,
      N.integralPoints.map (rationalConjugate (inertiaFixedField F) E G σ).toMonoidHom =
        N.integralPoints)
    (X : GenericLie (fixedFieldIntegers F) G) :
    GenericLie.baseChangeMap (fixedFieldIntegers F) S E G X ∈ N.lieLattice ↔
      X ∈ M.lieLattice := by
  have : Smooth N.group.X.hom := hN
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := isAffineHom_weilGroup (inertiaFixedField F) E G
  have hP := weilModel_isSmooth (fixedFieldIntegers F) (inertiaFixedField F) S E G N
  have hc := isFixedPointRepresentation_unit (inertiaFixedField F) E G
  have hf := hasFixedPointModel_weilModel F E S G htame M N hpoints hstable
  have hlie := fixedPointLieLattice F G (weilGroup (inertiaFixedField F) E G)
    (E ≃ₐ[inertiaFixedField F] E) (unitGaloisAutHom (inertiaFixedField F) E G)
    (AffineWeil.unit (inertiaFixedField F) E G) hc M.integralPoints _ hf M _ hM rfl hP rfl
  have h1 := mem_weilModel_lieLattice_unit_iff (fixedFieldIntegers F) (inertiaFixedField F)
    S E G N X
  rw [← hlie, Submodule.mem_comap]
  exact h1.symm

/-- **Lie lattice reflection through a tame cyclic extension.** Let `F` be a
nonarchimedean local field with maximal unramified extension `K` and integers `𝒪_K`,
let `E/K` be a finite cyclic Galois extension whose degree is prime to the residue
characteristic, and let `S` be a domain with fraction field `E` that is finite and
projective over `𝒪_K`. Let `G` be an affine group of finite type over `K`, `M` a smooth
model of `G` over `𝒪_K` and `N` a smooth model of `G_E` over `S`. If the group `N(S)` is
stable under coefficient conjugation by `Gal(E/K)` and its preimage in `G(K)` is `M(𝒪_K)`,
then a generic tangent vector `X ∈ Lie(G)` lies in the Lie lattice of `M` exactly when
its coefficient extension lies in the Lie lattice of `N`. -/
def TameLieLatticeReflectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E S : Type u) [Field E] [CommRing S] [IsDomain S] [Algebra S E] [IsFractionRing S E]
    [Algebra (inertiaFixedField F) E] [Algebra (fixedFieldIntegers F) S]
    [Algebra (fixedFieldIntegers F) E]
    [IsScalarTower (fixedFieldIntegers F) (inertiaFixedField F) E]
    [IsScalarTower (fixedFieldIntegers F) S E]
    [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E]
    [IsCyclic (E ≃ₐ[inertiaFixedField F] E)]
    [Module.Finite (fixedFieldIntegers F) S] [Module.Projective (fixedFieldIntegers F) S]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    ¬ ringChar 𝓀[F] ∣ Nat.card (E ≃ₐ[inertiaFixedField F] E) →
    ∀ (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
      (N : IntegralModel S E (AffineWeil.unitBaseChange (inertiaFixedField F) E G)),
      M.IsSmooth → N.IsSmooth →
      N.integralPoints.comap (rationalExtend (inertiaFixedField F) E G) = M.integralPoints →
      (∀ σ : E ≃ₐ[inertiaFixedField F] E,
        N.integralPoints.map (rationalConjugate (inertiaFixedField F) E G σ).toMonoidHom =
          N.integralPoints) →
      ∀ X : GenericLie (fixedFieldIntegers F) G,
        GenericLie.baseChangeMap (fixedFieldIntegers F) S E G X ∈ N.lieLattice ↔
          X ∈ M.lieLattice

theorem tameLieLatticeReflection : TameLieLatticeReflectionStatement.{u} := by
  intro F _ _ _ _ E S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ htame M N hM hN hpoints hstable X
  exact mem_lieLattice_iff_of_tame_pointReflection F E S G htame M N hM hN hpoints hstable X

end LieLattice

end Langlands.Geometry.Building.MaximalUnramified
