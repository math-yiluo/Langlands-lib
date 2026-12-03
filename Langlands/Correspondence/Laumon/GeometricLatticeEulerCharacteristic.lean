import Langlands.Correspondence.Laumon.GeometricCompactRationalModel
import Langlands.Correspondence.Laumon.GeometricCompactResidueModel
import Langlands.LinearAlgebra.CochainEulerCharacteristic

/-!
# Comparison of Euler characteristics from an integral complex on the geometric fibre

The rational comparison and the comparison with coefficients in a field `Λ` of
characteristic `ℓ` can use a single free complex of modules over the ring of integers
of the coefficient field. Its Euler characteristic is independent of the field along
which scalars are extended. The model condition is stated over any base field; the
equality of Euler characteristics assumes a finite base field of characteristic
different from `ℓ` and a separated scheme of finite type over it.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance 20000] ModuleCat.extendScalars_additive_succ

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] (E : FiniteIntermediateField ℓ)
  (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {Λ : Type (u + 1)} [Field Λ] [CharP Λ ℓ] (φ : integers ℓ E.1 →+* Λ)

private local instance : Fact (ringChar (AlgebraicClosure k)).Prime :=
  ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩

private local instance : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
  ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩

variable (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  (G : Sheaf Y.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))

/-- A geometric integral model realizes the rational complex by rationalization
and the sheaf of `Λ`-modules by residue reduction followed by étale scalar extension
along the map `κ_E → Λ` induced by `φ`. -/
def HasGeometricIntegralModel : Prop :=
  ∃ (T : Dᵇc((geometricFiberOver Y).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (B : DerivedCategory.Plus (Sheaf (geometricFiberOver Y).left.smallEtaleTopology
      (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)))),
    Nonempty ((schemeUpperStar ℓ Y.hom.geometricFiberProj).obj K ≅
      (integralConstructibleToPadicAlgCl ℓ E (geometricFiberOver Y).left).obj T) ∧
    Nonempty ((derivedReduction (geometricFiberOver Y).left ℓ E.1).obj T.obj ≅
      D(ν^*((geometricFiberOver Y).left)[ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)]).obj B.obj) ∧
    Nonempty ((Etale.sheafExtendScalars (integralResidueCoefficientMap ℓ E φ)
      (geometricFiberOver Y).left).leftDerivedFunctor.obj B.obj ≅
        (DerivedCategory.singleFunctor _ 0).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) Y.hom.geometricFiberProj).obj G))

set_option maxHeartbeats 1600000 in
/-- Over a finite field of characteristic different from `ℓ`, for `Y` separated and of
finite type, the compact-support Euler characteristics agree when both realizations are
identified with the corresponding scalar changes of an integral complex on the
geometric fibre. -/
theorem compactEulerCharacteristic_eq_of_geometricIntegralModel
    (h : HasGeometricIntegralModel ℓ E Y φ K G) :
    torsionCompactEulerCharacteristic Λ Y.hom G = compactEulerCharacteristic k ℓ Y K := by
  obtain ⟨T, B, ⟨eK⟩, ⟨eB⟩, ⟨eG⟩⟩ := h
  obtain ⟨P, a, b, ha, hb, hfree, hfinite, ⟨eP⟩⟩ :=
    exists_integralPointFiberFreeModel ℓ E (AlgebraicClosure k)
      ((integralGeometricLowerShriek ℓ E Y).obj T)
  let _ := ha
  let _ := hb
  let _ := hfree
  let _ := hfinite
  have hP := HomologicalComplex.finrankSupport_finite_of_isStrictlyBounded P a b
  let ρ := φ.comp (shrinkRingEquiv.{0, u} ℓ E.1).symm.toRingHom
  let σ := integersToULift.{u} ℓ E.1
  let PΛ := ((ModuleCat.extendScalars.{u + 1, u + 1, u + 1} ρ).mapHomologicalComplex (.up ℤ)).obj P
  let PQ := ((ModuleCat.extendScalars.{u + 1, u + 1, u + 1} σ).mapHomologicalComplex (.up ℤ)).obj P
  calc
    torsionCompactEulerCharacteristic Λ Y.hom G = PΛ.homologyEulerChar := by
      refine finsum_congr fun i ↦ ?_
      have hi := finrank_geometricCompactResidueModel ℓ E Y.hom T B P φ G hfree eP eB eG i
      exact congrArg (fun r : ℕ ↦ (i.negOnePow : ℤ) * (r : ℤ)) hi
    _ = PQ.homologyEulerChar :=
      HomologicalComplex.homologyEulerChar_extendScalars_eq.{u + 1, u + 1, u + 1, u + 1}
        ρ σ P hP
    _ = compactEulerCharacteristic k ℓ Y K := by
      refine finsum_congr fun i ↦ ?_
      have hi := finrank_geometricCompactRationalModel ℓ E Y T K P eK eP i
      exact congrArg (fun r : ℕ ↦ (i.negOnePow : ℤ) * (r : ℤ)) hi.symm

end Langlands.Henniart.Laumon
