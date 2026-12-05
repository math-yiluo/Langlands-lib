import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs

/-!
# The specialization input for the generic cone at the origin

`Langlands.Henniart.Laumon.CurvePerverseOriginGenericConeStatement` (module
`LocalFourierOriginPhaseInputs`) asserts that, for a complex `K` on the affine line with perverse
Weil realization, the restriction to the generic point `η` of the cone of the specialization map
of `K` at the origin is a lisse sheaf placed in degree `−1`. This file isolates the geometric
input of that statement, the injectivity of the specialization map on `𝓗⁻¹`, and states the
reduction of `CurvePerverseOriginGenericConeStatement` to it (Laumon 1987, (2.2.1) and the proof
of Lemme (2.2.1.1), printed p. 155; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed
p. 102).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **Specialization is injective on `𝓗⁻¹` of a perverse complex at the origin** (Laumon 1987,
(2.2.1) and the proof of Lemme (2.2.1.1), printed p. 155; Beilinson–Bernstein–Deligne 1982,
(4.0.1)–(4.0.2), printed p. 102). Let `k` be a finite field, `ℓ ≠ char k` a prime and `K` a
bounded constructible complex on the affine line whose Weil realization is perverse, and let
`K_T` be its restriction to the arithmetic henselian trait at the origin. For every proof `h`
that the restriction of sections of `K_T` to the closed point is invertible, the restriction to
the generic point `η` of the specialization map `Lb^* Li^* K_T ⟶ K_T` induces a monomorphism on
the cohomology objects in degree `−1`. -/
def CurvePerverseOriginSpecializationMonoStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K) →
      ∀ h : IsIso (traitSectionsRestriction (Profinite.padicAlgClRingObj ℓ)
          (localFourierOriginRestriction ℓ K)),
        Mono ((DerivedCategory.homologyFunctor _ (-1)).map
          ((L((puncturedEndToTrait k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).map
            (traitSpecializationMap (Profinite.padicAlgClRingObj ℓ)
              (localFourierOriginRestriction ℓ K) h)))

/-- **Reduction of the generic cone at the origin to the injectivity of specialization**
(Laumon 1987, (2.2.1) and the proof of Lemme (2.2.1.1), printed p. 155;
Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed p. 102):
`CurvePerverseOriginSpecializationMonoStatement` implies
`CurvePerverseOriginGenericConeStatement`, in the same universe `u`. -/
def CurvePerverseOriginGenericConeReductionStatement : Prop :=
  CurvePerverseOriginSpecializationMonoStatement.{u} →
    CurvePerverseOriginGenericConeStatement.{u}

end Langlands.Henniart.Laumon
