import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import Langlands.Correspondence.Laumon.VanishingCycles

/-!
# Reduction of Laumon's Lemme (2.5.3.2) to proper exchange, finiteness and an isolated support

Laumon's proof of Lemme (2.5.3.2) (`IsolatedNearbyCyclesSummandStatement`) combines three
results:

* the proper exchange of vanishing cycles with `ℓ`-adic coefficients
  (`VanishingCyclesAdicProperExchangeStatement`, SGA 7 XIII (2.1.7.1)), imported from
  `Langlands.Correspondence.Laumon.VanishingCycles`;
* the constructibility of nearby cycles on the strict charts
  (`StrictNearbyCyclesBoundedConstructibleStatement`, derived from SGA 4½ *Th. finitude*
  Théorème 3.2), stated here;
* the splitting of the stalk at an isolated point of the support off the stalk of a proper direct
  image (`IsolatedSupportCounitSplitStatement`), stated here: proper base change identifies the
  stalk of the direct image with the cohomology of the fibre, and the isolated point contributes
  a direct summand.

`IsolatedNearbyCyclesSummandReductionStatement` states that the three imply the lemma. The module
imports the proper exchange proposition and states two further inputs and the reduction; it
proves none of them.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **The stalk at an isolated point of the support splits off the stalk of a proper direct
image.** Let `κ` be a separably closed field with `ℓ` invertible, `p : Z ⟶ Y` a proper morphism
of separated schemes of finite type over `κ`, and `G` a bounded constructible `ℚ̄_ℓ`-complex on
`Z`. Let `z : Spec F ⟶ Z` be a geometric point at a closed point of `Z`, and suppose that some
open `U` of `Z` containing that point meets the support of `G` in the fibre of `p` through it only
at that point: the stalk `Lw^* G` vanishes at every geometric point `w` of `Z` lying in `U`, with
the same image in `Y` and a different image point. Then `Lz^*` of the counit
`Lp^* Rp_* G ⟶ G` is a split epimorphism. By proper base change its source is the cohomology of
the geometric fibre of `p` through `z` with coefficients in `G`, and the map is the restriction to
the stalk at `z`. -/
def IsolatedSupportCounitSplitStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : Type u) [Field κ] [IsSepClosed κ], ringChar κ ≠ ℓ →
    ∀ (Z Y : Scheme.{u}) (sZ : Z ⟶ Spec (.of κ)) (sY : Y ⟶ Spec (.of κ))
      [LocallyOfFiniteType sZ] [QuasiCompact sZ] [IsSeparated sZ]
      [LocallyOfFiniteType sY] [QuasiCompact sY] [IsSeparated sY]
      (p : Z ⟶ Y) [IsProper p], p ≫ sY = sZ →
      ∀ (G : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
          (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z))),
        boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z) G →
        ∀ (F : Type u) [Field F] [IsSepClosed F] (z : Spec (.of F) ⟶ Z),
          IsClosed ({z (IsLocalRing.closedPoint F)} : Set Z) →
          (∃ U : Z.Opens, z (IsLocalRing.closedPoint F) ∈ U ∧
            ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ Z),
              w (IsLocalRing.closedPoint Ω) ∈ U →
              p (w (IsLocalRing.closedPoint Ω)) = p (z (IsLocalRing.closedPoint F)) →
              w (IsLocalRing.closedPoint Ω) ≠ z (IsLocalRing.closedPoint F) →
              IsZero (L((w)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj G)) →
          IsSplitEpi (L((z)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
            ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) p).counit.app G))

/-- **Constructibility of nearby cycles on the strict charts** (derived from SGA 4½
*Th. finitude*, Théorème 3.2, which is stated there for torsion coefficients). For a finite field
`k` with `ℓ` invertible and a strict chart of finite type over the strict trait, the nearby
cycles `Ψ(K)` of a bounded constructible `ℚ̄_ℓ`-complex `K` on the chart form a bounded
constructible complex on the special fibre. -/
def StrictNearbyCyclesBoundedConstructibleStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k], ringChar k ≠ ℓ →
    ∀ (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (X : Scheme.{u})
      (f : X ⟶ Spec (.of A))
      [LocallyOfFiniteType (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)]
      (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
        Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι f)))),
      boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι f)) K →
      boundedConstructible
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChartSpecial ι f))
        (((traitNearbyModel ι f).nearbyCycles (Profinite.padicAlgClRingObj ℓ)).obj K)

/-- **Laumon, Lemme (2.5.3.2), reduced to its three inputs.** The proper exchange of vanishing
cycles with `ℓ`-adic coefficients, the constructibility of nearby cycles on the strict charts and
the splitting at an isolated point of the support imply `IsolatedNearbyCyclesSummandStatement`. -/
def IsolatedNearbyCyclesSummandReductionStatement : Prop :=
  VanishingCyclesAdicProperExchangeStatement.{u} → StrictNearbyCyclesBoundedConstructibleStatement.{u} →
    IsolatedSupportCounitSplitStatement.{u} → IsolatedNearbyCyclesSummandStatement.{u}

end Langlands.Henniart.Laumon
