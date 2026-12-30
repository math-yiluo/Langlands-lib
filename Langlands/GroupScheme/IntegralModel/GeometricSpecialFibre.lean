import Langlands.GroupScheme.IntegralModel.ResidueCoefficientComparison
import Langlands.GroupScheme.IntegralModel.SpectralIntegralPointAction
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.SemilinearPoints
import Langlands.Galois.Local.ResidueProjectionResidueField
import Langlands.Galois.Local.SeparableInertiaDefinitions

/-! # Frobenius equivariance of geometric reduction -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.IntegralModel.GeometricReduction

open GaloisPointComparison GaloisPoint
open Langlands.LocalGalois Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 30000
set_option maxRecDepth 12000

private theorem transfer {k L E : Type u} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra k E] (D : GroupScheme (Spec (CommRingCat.of k)))
    (e : L ≃ₐ[k] E) (β : Gal(L/k)) (hβ : ∀ z, β z = z ^ Nat.card k) :
    ∃ (t : rationalPoints (baseChanged k L D) →* Lie.AffinePoints D E)
      (φ : Gal(E/k)), Function.Injective t ∧ (∀ z, φ z = z ^ Nat.card k) ∧
      ∀ x, t (rationalConjugate k L D β x) = conjugate k E D φ (t x) := by
  let t := (Lie.affineMap D e.toAlgHom).comp (baseChangeCoeffEquiv k L D).toMonoidHom
  let φ := (e.symm.trans β).trans e
  refine ⟨t, φ, ?_, ?_, ?_⟩
  · have hi : Function.LeftInverse (Lie.affineMap D e.symm.toAlgHom)
        (Lie.affineMap D e.toAlgHom) := by
      intro z
      rw [← Lie.affineMap_comp, AlgEquiv.symm_comp, Lie.affineMap_id]
    exact hi.injective.comp (baseChangeCoeffEquiv k L D).injective
  · intro z
    change e (β (e.symm z)) = _
    rw [hβ, map_pow, AlgEquiv.apply_symm_apply]
  · intro x
    change Lie.affineMap D e.toAlgHom (baseChangeCoeffEquiv k L D _) =
      Lie.affineMap D φ.toAlgHom (Lie.affineMap D e.toAlgHom (baseChangeCoeffEquiv k L D x))
    rw [baseChangeCoeffEquiv_rationalConjugate]
    have h : e.toAlgHom.comp β.toAlgHom = φ.toAlgHom.comp e.toAlgHom := by
      ext z
      change e (β z) = e (β (e.symm (e z)))
      rw [AlgEquiv.symm_apply_apply]
    change Lie.affineMap D e.toAlgHom (Lie.affineMap D β.toAlgHom _) = _
    rw [← Lie.affineMap_comp, h, Lie.affineMap_comp]

private theorem transfer_comp {R A E : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A] [IsLocalHom (algebraMap R A)] [Field E]
    [Algebra (ResidueField R) E] (D : GroupScheme (Spec (CommRingCat.of (ResidueField R))))
    (e : ResidueField A ≃ₐ[ResidueField R] E) (β : Gal(ResidueField A/ResidueField R))
    (hβ : ∀ z, β z = z ^ Nat.card (ResidueField R))
    {U : GroupScheme (Spec (CommRingCat.of (ResidueField A)))} {X : Type u}
    (j : (GroupScheme.baseChange (Spec.algebraMap (ResidueField R) (ResidueField A))).obj D ≅ U)
    (s : X → rationalPoints U) (P : X → X → Prop)
    (h : ∀ x y, P x y → rationalPoints.map j.inv (s y) =
      rationalConjugate (ResidueField R) (ResidueField A) D β (rationalPoints.map j.inv (s x))) :
    ∃ (r : rationalPoints U →* Lie.AffinePoints D E) (φ : Gal(E/ResidueField R)),
      Function.Injective r ∧ (∀ z, φ z = z ^ Nat.card (ResidueField R)) ∧
      ∀ x y, P x y → r (s y) = conjugate (ResidueField R) E D φ (r (s x)) := by
  obtain ⟨t, φ, ht, hφ, he⟩ := transfer D e β hβ
  exact ⟨t.comp (rationalPoints.map j.inv), φ, ht.comp (rationalPoints.map_iso_injective j.symm),
    hφ, fun x y hy => (congrArg t (h x y hy)).trans (he _)⟩

section Comparison

variable {R K A L : Type u}
    [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Field L]
    [Algebra R A] [IsLocalHom (algebraMap R A)]
    [Algebra A L] [IsFractionRing A L] [Algebra K L] [Algebra R L]
    [IsScalarTower R A L] [IsScalarTower R K L]
    {G : GroupScheme (Spec (CommRingCat.of K))} (N : IntegralModel R K G)

omit [IsLocalRing R] [IsLocalRing A] [IsLocalHom (algebraMap R A)] in
private theorem generic_transport
    (σ : Gal(L/K)) (α : A ≃ₐ[R] A)
    (hα : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (x y : (N.baseChange A L).integralSections)
    (hy : baseChangeCoeffEquiv K L G ((N.baseChange A L).integralPointMap y) =
      conjugate K L G σ (baseChangeCoeffEquiv K L G
        ((N.baseChange A L).integralPointMap x))) :
    y = N.coefficientConjugateSection A L α x := by
  apply (N.baseChange A L).integralPointMap_injective
  refine Eq.trans ?_ (N.integralPointMap_coefficientConjugateSection A L α σ hα x).symm
  exact (baseChangeCoeffEquiv K L G).injective
    (hy.trans (baseChangeCoeffEquiv_rationalConjugate K L G σ _).symm)

private theorem residue_transport
    (σ : Gal(L/K)) (α : A ≃ₐ[R] A)
    (hα : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (x y : (N.baseChange A L).integralSections)
    (hy : baseChangeCoeffEquiv K L G ((N.baseChange A L).integralPointMap y) =
      conjugate K L G σ (baseChangeCoeffEquiv K L G
        ((N.baseChange A L).integralPointMap x))) :
    rationalPoints.map (N.specialFibreBaseChangeIso A L).inv ((N.baseChange A L).reduction y) =
      rationalConjugate (ResidueField R) (ResidueField A) N.specialFibre
        (ResidueField.mapAlgEquiv' α) (rationalPoints.map (N.specialFibreBaseChangeIso A L).inv
          ((N.baseChange A L).reduction x)) := by
  have hy' := generic_transport N σ α hα x y hy
  have hr := (congrArg (N.residueBaseChangePoint A L) hy').trans
    (N.residueBaseChangePoint_coefficientConjugateSection A L α x)
  exact hr

private theorem comparison {E : Type u} [Field E] [Algebra (ResidueField R) E]
    (σ : Gal(L/K)) (α : A ≃ₐ[R] A)
    (hα : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (e : ResidueField A ≃ₐ[ResidueField R] E)
    (hβ : ∀ z, ResidueField.mapAlgEquiv' α z = z ^ Nat.card (ResidueField R)) :
    ∃ (r : rationalPoints (N.baseChange A L).specialFibre →*
        Lie.AffinePoints N.specialFibre E) (φ : Gal(E/ResidueField R)),
      Function.Injective r ∧ (∀ z, φ z = z ^ Nat.card (ResidueField R)) ∧
      ∀ x y : (N.baseChange A L).integralSections,
        baseChangeCoeffEquiv K L G ((N.baseChange A L).integralPointMap y) =
          conjugate K L G σ (baseChangeCoeffEquiv K L G
            ((N.baseChange A L).integralPointMap x)) →
        r ((N.baseChange A L).reduction y) = conjugate (ResidueField R) E N.specialFibre φ
          (r ((N.baseChange A L).reduction x)) := by
  exact transfer_comp N.specialFibre e (ResidueField.mapAlgEquiv' α) hβ
    (N.specialFibreBaseChangeIso A L) (N.baseChange A L).reduction
    (fun x y => baseChangeCoeffEquiv K L G ((N.baseChange A L).integralPointMap y) =
      conjugate K L G σ (baseChangeCoeffEquiv K L G ((N.baseChange A L).integralPointMap x)))
    (residue_transport N σ α hα)

end Comparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "κ" => ResidueField (sepClosureIntegers F)
local notation "Ω" => AlgebraicClosure (ResidueField (Valuation.valuationSubring (valuation F)))

local instance geoSpecialNontriviallyNormedField : NontriviallyNormedField F := localNormedField F
local instance geoSpecialIsUltrametricDist : IsUltrametricDist F := localNormedField_ultrametric F
local instance geoSpecialCompleteSpace : CompleteSpace F := localNormedField_complete F
local instance geoSpecialAlgebra : Algebra ↥𝒪[F] (sepClosureIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := valuation F) (vA := sepClosureValuation F)
local instance geoSpecialIsScalarTower : IsScalarTower ↥𝒪[F] (sepClosureIntegers F) (SeparableClosure F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := valuation F) (vA := sepClosureValuation F)
local instance geoSpecialIsLocalHom : IsLocalHom (algebraMap ↥𝒪[F] (sepClosureIntegers F)) :=
  integerToSepClosure_isLocalHom F

private def integralAut (σ : Gal(K/F)) : O ≃ₐ[↥𝒪[F]] O :=
  { (integerAut F K σ).toRingEquiv with
    commutes' := fun a => Subtype.ext (σ.commutes (a : F)) }

private def residueEquiv : κ ≃ₐ[𝓀[F]] Ω :=
  { SepClosed.residueClosureEquiv F K with
    commutes' := by
      intro a
      obtain ⟨a, rfl⟩ := residue_surjective a
      exact SepClosed.residueClosureEquiv_residue_integerMap F K a }

/-- Reduction of an extended integral section into geometric points of the
original special fibre, equivariant for any lift of arithmetic Frobenius. -/
theorem exists_geometric_map (N : IntegralModel 𝒪[F] F G)
    (σ : Gal(K/F)) (hσ : ∀ z, separableResidueHom F σ z = z ^ Nat.card 𝓀[F]) :
    ∃ (r : rationalPoints (N.baseChange O K).specialFibre →*
        Lie.AffinePoints N.specialFibre Ω) (φ : Gal(Ω/𝓀[F])),
      Function.Injective r ∧ (∀ z, φ z = z ^ Nat.card 𝓀[F]) ∧
      ∀ x y : (N.baseChange O K).integralSections,
        baseChangeCoeffEquiv F K G ((N.baseChange O K).integralPointMap y) =
          conjugate F K G σ (baseChangeCoeffEquiv F K G
            ((N.baseChange O K).integralPointMap x)) →
        r ((N.baseChange O K).reduction y) = conjugate 𝓀[F] Ω N.specialFibre φ
          (r ((N.baseChange O K).reduction x)) := by
  let α := integralAut σ
  let β := ResidueField.mapAlgEquiv' α
  have hβ : ∀ z, β z = z ^ Nat.card 𝓀[F] := by
    intro z
    obtain ⟨a, rfl⟩ := residue_surjective z
    exact hσ (residue O a)
  exact comparison N σ α rfl (residueEquiv (F := F)) hβ

end Langlands.GroupScheme.IntegralModel.GeometricReduction
