import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverTorusModelReduction
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.IntegralModel.UnramifiedIntegralPointAction
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.ValuativeIntegralPoints
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.GroupScheme.Descent.RelativeQuasiSplitDatum
import Langlands.GroupScheme.Descent.ValuationIntegerCover
import Langlands.GroupScheme.Rational.TensorTorusPoints
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Simply connected central covers over the integers of a local field, by unramified descent -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Simple connectedness of the geometric fibres descends along a surjective base change. -/
theorem IsFibrewiseSimplyConnected.of_baseChange {S T : Scheme.{u}} (b : T ⟶ S) [Surjective b]
    {G : GroupScheme S} (hG : IsFibrewiseSimplyConnected ((GroupScheme.baseChange b).obj G)) :
    IsFibrewiseSimplyConnected G := by
  intro s
  obtain ⟨t, rfl⟩ := b.surjective s
  have himage : (geometricPoint T t ≫ b)
      (IsLocalRing.closedPoint (AlgebraicClosure (T.residueField t))) = b t := by
    change b (T.fromSpecResidueField t _) = b t
    rw [Scheme.fromSpecResidueField_apply]
  have hfield := fieldSimplyConnected_iff_geometricFiber G (geometricPoint T t ≫ b)
  rw [himage] at hfield
  exact hfield.mp ((hG t).of_iso (baseChangeCompIso b (geometricPoint T t) G))

/-- Simple connectedness of the geometric fibres is invariant under isomorphism. -/
theorem IsFibrewiseSimplyConnected.of_iso {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H)
    (hH : IsFibrewiseSimplyConnected H) : IsFibrewiseSimplyConnected G :=
  fun s => (hH s).of_iso ((GroupScheme.baseChange (geometricPoint S s)).mapIso e)

namespace IntegralModel

open Langlands.LocalGalois.Separable GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance localCoverIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance localCoverIsScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- A universally closed homomorphism into the unramified base change of a model identifies the
integral points of its source with the preimage of the integral points of the target. -/
theorem baseChangeUnramified_comap_integralPoints {G Sc : GroupScheme (Spec (CommRingCat.of F))}
    (𝒢M : LocalFieldIntegralModel F G) (π₀ : Sc ⟶ G)
    {M' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) Sc)}
    (ψ : M'.Hom 𝒢M.baseChangeUnramified
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map π₀))
    [UniversallyClosed ψ.hom.hom.hom.left] :
    𝒢M.baseChangeUnramified.integralPoints.comap
        (rationalPoints.map ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map π₀)) =
      M'.integralPoints :=
  ψ.comap_integralPoints_of_universallyClosed

/-- The integral points of such a source model are stable under the Galois group of the maximal
unramified extension. -/
theorem baseChangeUnramified_rationalConjugate_mem {G Sc : GroupScheme (Spec (CommRingCat.of F))}
    (𝒢M : LocalFieldIntegralModel F G) (π₀ : Sc ⟶ G)
    {M' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) Sc)}
    (ψ : M'.Hom 𝒢M.baseChangeUnramified
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map π₀))
    [UniversallyClosed ψ.hom.hom.hom.left]
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (g) (hg : g ∈ M'.integralPoints) :
    rationalConjugate F (inertiaFixedField F) Sc σ g ∈ M'.integralPoints := by
  have hpts := baseChangeUnramified_comap_integralPoints 𝒢M π₀ ψ
  rw [← hpts] at hg ⊢
  change rationalPoints.map _ (rationalConjugate F _ Sc σ g) ∈
    𝒢M.baseChangeUnramified.integralPoints
  rw [← TensorTorusPoints.rationalConjugate_map]
  exact (𝒢M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ _).mpr hg


/-- **Descent of a finite homomorphism.** A smooth model `M'` over the maximal unramified integers,
with a universally closed homomorphism `ψ` into the unramified base change of a model `N` extending
the base change of `f`, descends to a smooth model `M` over `𝒪[F]` with a homomorphism `φ` extending
`f`, whose base change is `ψ` up to the descent isomorphism. -/
theorem exists_descent_of_universallyClosed_hom {G H : GroupScheme (Spec (CommRingCat.of F))}
    (N : LocalFieldIntegralModel F H) (f : G ⟶ H)
    (M' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) G)) (hM' : M'.IsSmooth)
    (ψ : M'.Hom N.baseChangeUnramified
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map f))
    [UniversallyClosed ψ.hom.hom.hom.left] :
    ∃ (M : LocalFieldIntegralModel F G) (φ : M.Hom N f)
      (e : M.baseChangeUnramified.Iso M' (CategoryTheory.Iso.refl _)),
      (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))).map φ.hom =
        e.iso.hom ≫ ψ.hom := by
  have hpts := baseChangeUnramified_comap_integralPoints N f ψ
  obtain ⟨M, hMs, ⟨e⟩⟩ := unramifiedSmoothModelDescent F G M' hM'
    (fun σ g hg => baseChangeUnramified_rationalConjugate_mem N f ψ σ g hg)
  obtain ⟨φ⟩ := unramifiedSmoothHomExtension F G H f M N hMs (by
    intro g hg
    rw [e.integralPoints_eq, ← hpts] at hg
    exact hg)
  refine ⟨M, φ, e, ?_⟩
  let χ : M.baseChangeUnramified.Hom N.baseChangeUnramified
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map f) :=
    ⟨e.iso.hom ≫ ψ.hom, by
      rw [Functor.map_comp, Category.assoc, ψ.generic_comm, ← Category.assoc, e.generic_comm,
        CategoryTheory.Iso.refl_hom, Category.comp_id]⟩
  exact (φ.baseChangeCoefficients (fixedFieldIntegers F) (inertiaFixedField F)).hom_eq χ

/-- A simply connected central cover over the maximal unramified integers descends to `𝒪[F]`. -/
theorem exists_simplyConnectedCentralCover_of_unramified
    {𝒢 : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (h𝒢 : IsReductive 𝒢)
    (hss : ∀ s : Spec (CommRingCat.of ↥𝒪[F]), IsSemisimple (geometricFiber 𝒢 s))
    {Sc : GroupScheme (Spec (CommRingCat.of F))}
    (π₀ : Sc ⟶ (GroupScheme.baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒢)
    (hSc : IsSimplyConnected Sc) (hπ₀ : IsCentralIsogeny π₀)
    {𝒞 : GroupScheme (Spec (CommRingCat.of (fixedFieldIntegers F)))}
    (π : 𝒞 ⟶ (GroupScheme.baseChange (Spec.algebraMap (↥𝒪[F]) (fixedFieldIntegers F))).obj 𝒢)
    (h𝒞 : IsReductive 𝒞) (h𝒞sc : IsFibrewiseSimplyConnected 𝒞) (hπ : IsCentralIsogeny π) :
    ∃ (C : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (p : C ⟶ 𝒢),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny p := by
  classical
  let b : Spec (CommRingCat.of (fixedFieldIntegers F)) ⟶ Spec (CommRingCat.of ↥𝒪[F]) :=
    Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)
  have hfpqc := valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)
  have : Surjective b := hfpqc.1
  have : Flat b := hfpqc.2.1
  have : QuasiCompact b := hfpqc.2.2
  have : IsAffineHom 𝒢.X.hom := h𝒢.isAffineHom
  have : Smooth 𝒢.X.hom := h𝒢.smooth
  have : IsAffineHom 𝒞.X.hom := h𝒞.isAffineHom
  have : Smooth 𝒞.X.hom := h𝒞.smooth
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let G₀ := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj 𝒢
  let 𝒢M : LocalFieldIntegralModel F G₀ := { group := 𝒢, genericIso := Iso.refl _ }
  let 𝒢U := 𝒢M.baseChangeUnramified
  -- The two simply connected covers of the generic group over `inertiaFixedField F`.
  let π₀K := (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map π₀
  let πK := (GroupScheme.baseChange
    (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).map π ≫ 𝒢U.genericIso.hom
  have hG₀ : IsSemisimple G₀ := h𝒢.isSemisimple_baseChange hss _
  have hG₀K : IsSemisimple (baseChanged F (inertiaFixedField F) G₀) :=
    isSemisimpleFieldExtension F (inertiaFixedField F) G₀ hG₀
  have hcov₀ : IsSimplyConnectedCover π₀K := by
    have hsc : IsSimplyConnected (baseChanged F (inertiaFixedField F) Sc) :=
      (isSimplyConnected_fieldExtension_iff Sc).2 hSc
    have hi : IsCentralIsogeny π₀K := hπ₀.baseChange _
    exact ⟨hG₀K, hsc, hi,
      simplyConnectedCentralCoverUniversalProperty (inertiaFixedField F) _ _ _ hsc hG₀K hi⟩
  have hcov : IsSimplyConnectedCover πK := by
    have hsc : IsSimplyConnected ((GroupScheme.baseChange
        (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).obj 𝒞) :=
      (fieldSimplyConnected_iff_geometricFiber 𝒞
        (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).2 (h𝒞sc _)
    have hi : IsCentralIsogeny πK :=
      (hπ.baseChange (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).comp_iso
        𝒢U.genericIso
    exact ⟨hG₀K, hsc, hi,
      simplyConnectedCentralCoverUniversalProperty (inertiaFixedField F) _ _ _ hsc hG₀K hi⟩
  let eC : baseChanged F (inertiaFixedField F) Sc ≅ (GroupScheme.baseChange
      (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).obj 𝒞 :=
    hcov₀.iso hcov
  have heC : eC.hom ≫ πK = π₀K := hcov₀.iso_hom_comp hcov
  -- The cover over `fixedFieldIntegers F` as an integral model of the base-changed simply
  -- connected group.
  let M' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) Sc) :=
    { group := 𝒞, genericIso := eC.symm }
  let ψ : M'.Hom 𝒢U π₀K := ⟨π, by
    change _ = eC.inv ≫ π₀K
    rw [← heC, Iso.inv_hom_id_assoc]⟩
  have : IsFinite π.hom.hom.left := hπ.isFinite
  have : UniversallyClosed ψ.hom.hom.hom.left := by
    change UniversallyClosed π.hom.hom.left
    infer_instance
  obtain ⟨M, φ, e, hbc⟩ := exists_descent_of_universallyClosed_hom 𝒢M π₀ M'
    (show Smooth 𝒞.X.hom from inferInstance) ψ
  refine ⟨M.group, φ.hom, ?_, ?_, ?_⟩
  · exact IsReductive.of_baseChange b (h𝒞.of_iso e.iso)
  · exact IsFibrewiseSimplyConnected.of_baseChange b (h𝒞sc.of_iso e.iso)
  · have h := hπ.iso_comp e.iso
    change IsCentralIsogeny (e.iso.hom ≫ ψ.hom) at h
    rw [← hbc] at h
    exact centralIsogenyFpqcReflection _ _ _ _ _ φ.hom h

end IntegralModel

open Langlands.LocalGalois.Separable

attribute [local instance] IntegralModel.localCoverIntegerAlgebra

/-- Existence of a simply connected central cover over a strictly Henselian local ring, for a
reductive group scheme with semisimple geometric fibres. -/
def StrictlyHenselianSimplyConnectedCentralCover : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (G : GroupScheme (Spec (CommRingCat.of A))), IsReductive G →
    (∀ s : Spec (CommRingCat.of A), IsSemisimple (geometricFiber G s)) →
    ∃ (C : GroupScheme (Spec (CommRingCat.of A))) (p : C ⟶ G),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny p

/-- Simply connected central covers over the integers of a nonarchimedean local field, from
simply connected central covers over strictly Henselian local rings, applied to the integers of
the maximal unramified extension. -/
theorem localSimplyConnectedCentralCover_of_strictlyHenselian
    (h : StrictlyHenselianSimplyConnectedCentralCover.{u}) :
    LocalSimplyConnectedCentralCover.{u} := by
  intro F _ _ _ _ 𝒢 h𝒢 hss Sc π₀ hSc hπ₀
  let b : Spec (CommRingCat.of (fixedFieldIntegers F)) ⟶ Spec (CommRingCat.of ↥𝒪[F]) :=
    Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (residueToFixedField F).toAlgebra
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  obtain ⟨𝒞, π, h𝒞, h𝒞sc, hπ⟩ := h (fixedFieldIntegers F) ((GroupScheme.baseChange b).obj 𝒢)
    (h𝒢.baseChange b)
    (fun s => (h𝒢.isSemisimple_baseChange hss (geometricPoint _ s ≫ b)).of_iso
      (baseChangeCompIso b (geometricPoint _ s) 𝒢).symm)
  exact IntegralModel.exists_simplyConnectedCentralCover_of_unramified h𝒢 hss π₀ hSc hπ₀ π h𝒞
    h𝒞sc hπ

/-- **Reductive models of the simply connected cover**, from simply connected central covers over
strictly Henselian local rings. -/
theorem simplyConnectedCoverModel_of_strictlyHenselianSimplyConnectedCentralCover
    (h : StrictlyHenselianSimplyConnectedCentralCover.{u}) :
    SimplyConnectedCoverModelStatement.{u} :=
  simplyConnectedCoverModel_of_localSimplyConnectedCentralCover
    (localSimplyConnectedCentralCover_of_strictlyHenselian h)

end Langlands.GroupScheme
