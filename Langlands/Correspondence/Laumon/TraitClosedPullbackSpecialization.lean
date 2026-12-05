import Langlands.Correspondence.Laumon.TraitSpecializationFibres
import Langlands.Correspondence.Laumon.TraitSpecializationQuotientCycles
import Langlands.Correspondence.Laumon.ChartSpecializationDevissage
import Langlands.Correspondence.Laumon.StrictChartSmoothUnit
import Langlands.Correspondence.Laumon.LocalFourierExactReduction
import WeilConjectures.TraceFormula.FieldDualizable

/-!
# Specialization on the closed pullback of the origin trait

On the henselian end trait `T` with origin `FourierEnd.zero` over a finite field `k`, with
structural map `b : T ⟶ Spec k`, rational closed point `i : Spec k ⟶ T` and generic open
immersion `j`, and with coefficients `ℚ̄_ℓ` for a prime `ℓ ≠ char k`, this module proves the two
vanishing-cycles clauses of `IsTraitSpecializationTriangle` for the identity chart.

The identity chart has the strict chart `T^nr`, with projection `π : T^nr ⟶ T`
(`strictChartProjection`) and closed immersion `i^nr` of its special fibre
(`(traitNearbyModel ι f).i`). For a complex `B` on `T`, the specialization map
`nearbySpecialization` goes from `L(i^nr)^* Lπ^* B` to the nearby cycles `Ψ(Lπ^* B)`
(`chartNearbyCycles`).

* `isIso_nearbySpecialization_endTraitBase`: specialization `L(i^nr)^* Lπ^* B ⟶ Ψ(Lπ^* B)` is
  invertible for `B = Lb^* C`, the pullback of a bounded constructible complex `C` on `Spec k`.
  The identity chart is smooth over the trait, so the unit specializes isomorphically
  (`isIso_strictChart_unit_of_smooth`); bounded constructible complexes on a field are dualizable
  (`isDualizable_point`), and specialization is invertible on the pullback of every complex in the
  triangulated envelope of the dualizable ones
  (`isIso_chartSpecialization_of_triangEnvelope_isDualizable`).
* `isIso_nearbySpecialization_traitClosedPullback`: the case `C = Li^* K`, that is
  `B = Lb^* Li^* K`, for a bounded constructible `K` on `T`.
* `isIso_chartConeMaps_map_traitSpecializationQuotient`: for the vanishing-cycles system
  `chartConeMaps` of the identity chart, the quotient map of the specialization triangle induces an
  isomorphism on vanishing cycles (`isIso_coneSystem_map_traitSpecializationQuotient` applied to
  the previous result at `K[1]`).
* `traitClosedPullbackNearbyIso`: the specialization map of `Lb^* Li^* K` as an isomorphism.

In Fu (2014), proof of Lemma 4.1, the complex `K'` attached to the triple
`(K_s̄, K_s̄, id)` is pulled back from the residue field: it is geometrically constant, the
action of `Gal(η̄/η)` on its generic entry is inflated from the residue action of `Gal(s̄/s)`, and
its specialization map is the identity of `K_s̄`. Its vanishing cycles therefore vanish. The first
two results are the analogue for `Lb^* Li^* K`, which plays the role of `K'` and keeps the residue
Galois action of `Li^* K`.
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

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k

variable (ℓ : ℕ) [Fact ℓ.Prime] [Finite k] [Fact (ringChar k ≠ ℓ)]

set_option hygiene false in
local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- Specialization on the identity chart of the origin trait is invertible on the pullback
`Lb^* C` of a bounded constructible complex `C` on the closed point. -/
theorem isIso_nearbySpecialization_endTraitBase (C : DΛ[Λℓ, Spec (.of k)])
    (hC : boundedConstructible (condensedRingObj Λℓ (Spec (.of k))) C) :
    IsIso (nearbySpecialization Λℓ (ι := ι₀) f₀ (L((b₀)^*⟦Λℓ⟧).obj C)) := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let Cb : Dᵇc((point k).left)⟦Λℓ⟧ := ⟨C, hC⟩
  have hη := isIso_strictChart_unit_of_smooth (ℓ := ℓ) (Fact.out : ringChar k ≠ ℓ) ι₀ f₀
  have hs := isIso_chartSpecialization_of_triangEnvelope_isDualizable ℓ (Y := point k) f₀
    (strictChartProjection ι₀ f₀ ≫ b₀) hη Cb
    (ObjectProperty.le_triangEnvelope _ _ (isDualizable_point ℓ Cb))
  exact (isIso_chartSpecialization_iff_of_iso Λℓ f₀
    ((leftDerivedUpperStarComp Λℓ (strictChartProjection ι₀ f₀) b₀).app C).symm).2 hs

/-- Specialization on the identity chart of the origin trait is invertible on the closed pullback
`Lb^* Li^* K` of a bounded constructible complex `K`. -/
theorem isIso_nearbySpecialization_traitClosedPullback (K : DΛ[Λℓ, T₀])
    (hK : boundedConstructible (condensedRingObj Λℓ T₀) K) :
    IsIso (nearbySpecialization Λℓ (ι := ι₀) f₀ (traitClosedPullback Λℓ K)) :=
  isIso_nearbySpecialization_endTraitBase ℓ _
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λℓ i₀ K hK)

/-- The quotient map of the specialization triangle of a bounded constructible complex induces
an isomorphism on the vanishing cycles of the functorial cones of specialization. -/
theorem isIso_chartConeMaps_map_traitSpecializationQuotient (K : DΛ[Λℓ, T₀])
    (hK : boundedConstructible (condensedRingObj Λℓ T₀) K)
    (h : IsIso (traitSectionsRestriction Λℓ K))
    (h₀ : IsIso (traitSpecializationExtension Λℓ K h)) :
    IsIso ((chartConeMaps (ι := ι₀) f₀).map Λℓ (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map
      (traitSpecializationQuotient Λℓ K h h₀))) := by
  let Q := boundedConstructible (condensedRingObj Λℓ T₀)
  have : Q.IsTriangulated := isTriangulated_boundedConstructible_padicAlgClRingObj _ ℓ
  have hK₁ : Q (K⟦(1 : ℤ)⟧) := Q.le_shift (1 : ℤ) K hK
  exact isIso_coneSystem_map_traitSpecializationQuotient Λℓ strictTraitGenericPointsWeaklyEtale
    (chartConeSystemOfCoefficients (ι := ι₀) f₀) rfl K h h₀
    (isIso_nearbySpecialization_traitClosedPullback ℓ _ hK₁)

/-- The specialization map of `Lb^* Li^* K` on the identity chart, for a bounded constructible
complex `K` on the origin trait, as an isomorphism. -/
def traitClosedPullbackNearbyIso (K : DΛ[Λℓ, T₀])
    (hK : boundedConstructible (condensedRingObj Λℓ T₀) K) :
    L(((traitNearbyModel ι₀ f₀).i)^*⟦Λℓ⟧).obj
        (strictChartPullback Λℓ ι₀ f₀ (traitClosedPullback Λℓ K)) ≅
      chartNearbyCycles Λℓ ι₀ f₀ (traitClosedPullback Λℓ K) :=
  @asIso _ _ _ _ _ (isIso_nearbySpecialization_traitClosedPullback ℓ K hK)

end Langlands.Henniart.Laumon
