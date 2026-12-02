import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import Langlands.Correspondence.Laumon.ZeroExtensionBoundedConstructible
import Langlands.Correspondence.Laumon.VanishingCycles
import WeilConjectures.Tactic.ExactModProofs

/-!
# The proper exchange for a compactification, from the adic proper exchange

Let `g : Y ⟶ Spec A`, `h : X ⟶ Y` and a compactification `X ⟶[j] Z ⟶[ḡ] Y` of `h`. If the strict
chart of `Y` is of finite type over the strict trait, the proper exchange
`compactifiedProperExchange : Ψ_Y(Rḡ_* j_! K) ⟶ Rḡ_{s*} Ψ_Z(j_! K)` is an isomorphism for every
bounded constructible `ℚ̄_ℓ`-complex `K` on `X^nr`, for `ℓ` invertible on the trait, under
`VanishingCyclesAdicProperExchangeStatement`. This is the first conjunct of the conclusion
of `IsolatedNearbyCyclesSummandStatement`. It makes explicit the proper-exchange step in the
proof of Laumon's Lemme (2.5.3.2). SGA 7 XIII (2.1.7.1) gives the torsion-coefficient exchange.

The chart map `ḡ` is proper, the squares of special and geometric generic fibres of `ḡ` are
Cartesian (`StrictChartFibreSquares`), the chart of `Z` is of finite type over the strict trait,
and `j_! K` is bounded constructible since the chart of `Z` is noetherian. The second part of the
adic proper exchange then gives a morphism of vanishing-cycles triangles whose second component is
the proper exchange of the model morphism of `ḡ` and is invertible.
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

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)

section Chart

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

include hu in
/-- The strict chart of `X₁` is of finite type over the strict trait if that of `X₂` is and `u`
is proper. -/
theorem locallyOfFiniteType_strictChartStructure_of_isProper [IsProper u]
    [LocallyOfFiniteType (strictChartStructure ι f₂)] :
    LocallyOfFiniteType (strictChartStructure ι f₁) := by
  rw [← strictChartMap_structure ι u hu]
  infer_instance

include hu in
/-- The strict chart of `X₁` is quasi-compact over the strict trait if that of `X₂` is and `u` is
proper. -/
theorem quasiCompact_strictChartStructure_of_isProper [IsProper u]
    [QuasiCompact (strictChartStructure ι f₂)] :
    QuasiCompact (strictChartStructure ι f₁) := by
  rw [← strictChartMap_structure ι u hu]
  infer_instance

end Chart

/-- A strict chart of finite type over the strict trait is a noetherian topological space: the
strict trait `S^nr` is the spectrum of a discrete valuation ring. -/
theorem noetherianSpace_strictChart {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [LocallyOfFiniteType (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)] :
    TopologicalSpace.NoetherianSpace (strictChart ι f) := by
  have : IsLocallyNoetherian (strictChart ι f) :=
    LocallyOfFiniteType.isLocallyNoetherian (strictChartStructure ι f)
  have : CompactSpace (strictChart ι f) :=
    QuasiCompact.compactSpace_of_compactSpace (strictChartStructure ι f)
  have : IsNoetherian (strictChart ι f) := {}
  infer_instance

/-- A component `α.app K` of a natural transformation is an isomorphism if it equals an
isomorphism. -/
theorem isIso_app_of_eq {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} {α : F ⟶ G}
    {K : C} {f : F.obj K ⟶ G.obj K} (h : α.app K = f) (hf : IsIso f) : IsIso (α.app K) :=
  h ▸ hf

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The second part of the adic proper exchange, read off for a single model morphism: the proper
exchange `Ψ_{X₂}(Ra_* K) ⟶ Ra'_* Ψ_{X₁}(K)` of a proper morphism of strict charts with Cartesian
special and geometric generic squares is an isomorphism at every bounded constructible
`ℚ̄_ℓ`-complex `K`. -/
theorem isIso_pushforwardExchange_of_adicProperExchange
    (H : VanishingCyclesAdicProperExchangeStatement.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type u} [Field k] (hℓ : ringChar k ≠ ℓ)
    {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    (ι₁ : A₁ →+* endStrictRing k) (ι₂ : A₂ →+* endStrictRing k) {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)}
    [LocallyOfFiniteType (strictChartStructure ι₁ f₁)] [QuasiCompact (strictChartStructure ι₁ f₁)]
    [LocallyOfFiniteType (strictChartStructure ι₂ f₂)] [QuasiCompact (strictChartStructure ι₂ f₂)]
    (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
    [IsProper a] (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
        (strictChart ι₁ f₁)) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι₁ f₁))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (strictChart ι₁ f₁)) K) :
    IsIso ((φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K) := by
  obtain ⟨θ, -, hθ, -, hiso, -⟩ :=
    (H ℓ k hℓ A₁ A₂ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ hφ hi hε).2.1 K hK
  have h := isIso_app_of_eq hθ.symm hiso
  exact_mod_proofs h

section Compactification

variable {X Y : Scheme.{u}} (g : Y ⟶ Spec (.of A)) {h : X ⟶ Y} (c : Compactification h)

/-- The zero extension `j_! K` of a bounded constructible complex on `X^nr` to the chart `Z^nr` of
a compactification is bounded constructible, if the chart of `Y` is of finite type over the strict
trait. -/
theorem boundedConstructible_compactifiedZeroExtension
    [LocallyOfFiniteType (strictChartStructure ι g)] [QuasiCompact (strictChartStructure ι g)]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g)))))
    (hK : boundedConstructible (condensedRingObj Λ (strictChart ι (h ≫ g))) K) :
    boundedConstructible (condensedRingObj Λ (strictChart ι (c.g ≫ g)))
      (compactifiedZeroExtension ι Λ g c K) := by
  have := locallyOfFiniteType_strictChartStructure_of_isProper ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have := quasiCompact_strictChartStructure_of_isProper ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have := noetherianSpace_strictChart ι (c.g ≫ g)
  exact boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace Λ _ K hK

/-- Under the adic proper exchange hypothesis, if the strict chart of `Y` is of finite type
over the strict trait and `ℓ` is invertible there, the compactification exchange
`Ψ_Y(Rḡ_* j_! K) ⟶ Rḡ_{s*} Ψ_Z(j_! K)` is an isomorphism at every bounded constructible
`ℚ̄_ℓ`-complex `K` on `X^nr`. -/
theorem isIso_compactifiedProperExchange_of_adicProperExchange
    (H : VanishingCyclesAdicProperExchangeStatement.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ringChar k ≠ ℓ)
    [LocallyOfFiniteType (strictChartStructure ι g)] [QuasiCompact (strictChartStructure ι g)]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι (h ≫ g)))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (strictChart ι (h ≫ g))) K) :
    IsIso (compactifiedProperExchange ι (Profinite.padicAlgClRingObj ℓ) g c K) := by
  have := locallyOfFiniteType_strictChartStructure_of_isProper ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have := quasiCompact_strictChartStructure_of_isProper ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have h := isIso_pushforwardExchange_of_adicProperExchange H ℓ hℓ ι ι
    (strictChartMap ι c.g rfl) (strictChartSpecialMap ι c.g rfl)
    (traitNearbyModelMap ι c.g rfl) rfl (isPullback_strictChartSpecialMap ι c.g rfl)
    (isPullback_traitNearbyGenericMap ι c.g rfl) _
    (boundedConstructible_compactifiedZeroExtension ι _ g c K hK)
  unfold compactifiedProperExchange
  cast_proofs h

end Compactification

end Langlands.Henniart.Laumon
