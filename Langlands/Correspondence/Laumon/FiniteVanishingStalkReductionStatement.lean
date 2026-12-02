import Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement

/-!
# Finite vanishing stalks from the inertia action on the vanishing cycles

The second part of `FiniteNearbyVanishingStalkActionStatement` asks for a compatible system of
maps on the chosen vanishing cycles `Φ` of a strict chart whose action on the stalks at finite
levels is continuous. At the level of sheaves this continuity is that of SGA 7 XIII,
Définition 1.1.2 and Construction 1.2.4: the vanishing cycles of 2.1.1 are complexes on the
topos `X_s ×_s η`, whose cohomology sheaves carry a continuous action of the Galois group. For a
constructible sheaf on the special fibre it means that an open subgroup of the inertia group
acts trivially.

This module states that property of a system of maps as `IsFiniteVanishingInertiaTrivial`, and
the existence of a system of maps over `Ω_s` with it as `StrictChartVanishingMapsInertiaStatement`.
`FiniteNearbyVanishingStalkActionReductionStatement` says that this existence statement and
the finiteness of the nearby cycles of strict charts (`StrictChartNearbyConstructibleStatement`)
imply `FiniteNearbyVanishingStalkActionStatement`.
-/

universe u

open CategoryTheory AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

/-- An open subgroup of the inertia group acts trivially on the `n`-th cohomology sheaf of the
vanishing cycles `Φ(B)` through the maps `S.act`: there is an open subgroup `U` of
`Gal(Ω_s/K')` such that for every `σ ∈ U` fixing `K^nr` the endomorphism
`Φ(B) ≅ L(𝟙)^* Φ(B) = L(s_σ)^* Φ(B) ⟶ Φ(B)` given by `S.act Λ B σ` induces the identity on
`Hⁿ(Φ(B))`. The identification `L(𝟙)^* Φ(B) = L(s_σ)^* Φ(B)` is transport along a proof `e`
that `s_σ` is the identity; such a proof exists for every `σ` fixing `K^nr`. -/
def IsVanishingInertiaTrivial (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ) : Prop :=
  ∃ U : Subgroup Gal(endGenericClosure k/endField k),
    IsOpen (U : Set Gal(endGenericClosure k/endField k)) ∧
    ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      ∀ e : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _,
      (DerivedCategory.homologyFunctor _ n).map
        ((leftDerivedUpperStarId Λ _).inv.app (vanishingCycles Λ (ι := endStrictRingHom k) f B) ≫
          eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
            (vanishingCycles Λ (ι := endStrictRingHom k) f B)) e.symm) ≫
          S.act Λ B σ (strictRingGalois_comp_endStrictRingHom σ)) = 𝟙 _

/-- At finite levels an open subgroup of the inertia group acts trivially through `S.act` on
each cohomology sheaf of the vanishing cycles of a bounded constructible complex: for every
finite discrete ring `T` in which the characteristic of `k` is invertible, every bounded
constructible complex `B` of sheaves of `T`-modules on `X` and every `n`,
`IsVanishingInertiaTrivial` holds for `Hⁿ(Φ(B))`. -/
def IsFiniteVanishingInertiaTrivial {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (S : VanishingCyclesMaps (endStrictRingHom k) f) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T], IsUnit (ringChar k : T) →
    ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T) X))),
      boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B →
    ∀ n : ℤ, IsVanishingInertiaTrivial (Profinite.continuousMapRingObj T) S B n

/-- **Maps on the vanishing cycles with a continuous inertia action at finite levels**, a premise
for the pro-étale setting with condensed coefficients (SGA 7 XIII, 2.1.1, pp. 98–99, with the
continuity of Définition 1.1.2, p. 87, and Construction 1.2.4, p. 91): for a finite field `k`
and a chart `f : X ⟶ Spec R` that is locally of finite type and quasi-compact, there are maps
`S` on the chosen vanishing cycles that are functorial, equivariant and compatible with the
coefficient changes, as in `VanishingCyclesMapsStatement`, and on which an open subgroup of the
inertia group acts trivially at finite levels (`IsFiniteVanishingInertiaTrivial`). -/
def StrictChartVanishingMapsInertiaStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f,
      S.IsFunctorial ∧ S.IsEquivariant ∧ S.IsCoefficientCompatible ∧
        IsFiniteVanishingInertiaTrivial S

/-- **The finite nearby and vanishing stalks from their two inputs**:
`StrictChartNearbyConstructibleStatement` and `StrictChartVanishingMapsInertiaStatement`
imply `FiniteNearbyVanishingStalkActionStatement`, all in the same universe `u`. -/
def FiniteNearbyVanishingStalkActionReductionStatement : Prop :=
  StrictChartNearbyConstructibleStatement.{u} → StrictChartVanishingMapsInertiaStatement.{u} →
    FiniteNearbyVanishingStalkActionStatement.{u}

end Langlands.Henniart.Laumon
