import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.HenniartLadicClasses
import WeilConjectures.CategoryTheory.RingObjects.GlobalSections

/-!
# Continuity of the nearby and vanishing stalks

At a rational point of the special fibre the whole arithmetic Galois group acts on the stalks of
the nearby and vanishing cycles of an arithmetic input. The statements say that at finite levels
the stalk cohomology is finite with a continuous action, that at the integral level it is finitely
generated, and that after rationalization each cohomology group is a continuous ℓ-adic
representation defined over a finite extension of `ℚ_ℓ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

section Stalks

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The coefficient complex of the stalk of a complex `C` on the special fibre at a point `x`:
the terminal sections of the direct image to `Spec ℤ` of `Lx^* C`, as for
`arithmeticNearbyStalkComplex`. -/
abbrev pointStalkComplex
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
    (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C))

/-- The `n`-th cohomology module of the stalk coefficient complex. -/
abbrev pointStalkCohomology
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ) :=
  (DerivedCategory.homologyFunctor _ n).obj (pointStalkComplex Λ f C x)

/-- The `n`-th cohomology module of the stalk coefficient complex
`arithmeticNearbyStalkComplex Λ B x` of the nearby cycles of `B`. -/
abbrev nearbyStalkCohomology
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ) :=
  (DerivedCategory.homologyFunctor _ n).obj
    (arithmeticNearbyStalkComplex (ι := ι) (f := f) Λ B x)

/-- The action of `σ` on the stalk coefficient complex of `C` at `x` induced by maps
`act σ : L(s_σ)^* C ⟶ C`, for a map `τ` of the point with `x ≫ s_σ = Spec τ ≫ x`. It is formed as
`arithmeticNearbyStalkAction` is from `nearbyCyclesAction`. -/
def pointStalkAction
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkComplex Λ f C x ⟶ pointStalkComplex Λ f C x :=
  let move : L((x ≫ strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ L((x)^*⟦Λ⟧).obj C :=
    (leftDerivedUpperStarComp Λ x (strictChartSpecialGalois f σ hσ)).hom.app _ ≫
      L((x)^*⟦Λ⟧).map (act σ hσ)
  let transport : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶
      L((x)^*⟦Λ⟧).obj C :=
    (leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom τ)) x).inv.app _ ≫
      eqToHom (congrArg (fun y : Spec (.of F) ⟶ strictChartSpecial ι f => (L((y)^*⟦Λ⟧)).obj C)
        hx.symm) ≫ move
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj C)) ≫
        transport))

end Stalks

section Rational

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}

/-- The action of the whole arithmetic Galois group on the stalk coefficient complex of `C` at the
lift of a rational special point, as for `rationalNearbyStalkAction`. -/
def rationalPointStalkAction
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k)) :
    pointStalkComplex Λ f C (rationalStrictChartPoint (f := f) x₀ hx₀) ⟶
      pointStalkComplex Λ f C (rationalStrictChartPoint (f := f) x₀ hx₀) :=
  pointStalkAction Λ f C act (rationalStrictChartPoint (f := f) x₀ hx₀) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ)

end Rational

/-- A family of endomorphisms `ρ g` of a module, indexed by a topological space, is continuous
for the discrete topology of the module: every orbit map `g ↦ ρ g v` is locally constant, that
is, each of its fibres `{g | ρ g v = w}` is open. No law is required of the family. For an
action of a topological group this holds as soon as the stabilizer of every element is open. -/
def IsDiscreteContinuousAction {G : Type u} [TopologicalSpace G] {R : Type*} [Ring R]
    {M : ModuleCat.{u + 1} R} (ρ : G → (M ⟶ M)) : Prop :=
  ∀ v w : M, IsOpen {g : G | (ρ g).hom v = w}

/-- A `Γ ℚ̄_ℓ`-module with a family of endomorphisms is a continuous ℓ-adic representation defined
over a finite extension of `ℚ_ℓ`: it is isomorphic, compatibly with the scalars `ℚ̄_ℓ ≅ Γ ℚ̄_ℓ`
(`Profinite.PadicAlgCl.constRingHom`) and the actions, to a finite-dimensional representation
which is `IsLadicContinuous` and `IsLadicDefinedOverFiniteExtension`. -/
def IsContinuousFiniteModelStalk (ℓ : ℕ) [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)))
    (ρ : G → (M ⟶ M)) : Prop :=
  ∃ V : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G,
    LocalNumerical.IsLadicContinuous ℓ V ∧ LocalNumerical.IsLadicDefinedOverFiniteExtension ℓ V ∧
      ∃ e : V ≃+ M, (∀ (c : PadicAlgCl ℓ) (v : V),
          e (c • v) = Profinite.PadicAlgCl.constRingHom ℓ c • e v) ∧
        ∀ (g : G) (v : V), e (V.representation g v) = (ρ g).hom (e v)

/-- The action of a family of maps `S` on the vanishing cycles is continuous on the stalks at
finite levels: for every finite discrete ring `T` in which the characteristic of `k` is
invertible, every bounded constructible `B` and every rational point, the stalk cohomology of
`Φ(B)` is finite and the orbit maps of the arithmetic Galois group acting through `S.act` are
continuous for the discrete topology. -/
def IsFiniteVanishingStalkContinuous {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (S : VanishingCyclesMaps (endStrictRingHom k) f) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T], IsUnit (ringChar k : T) →
    ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T) X))),
      boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B →
    ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
      (n : ℤ),
      Finite (pointStalkCohomology (Profinite.continuousMapRingObj T) f
        (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B)
        (rationalStrictChartPoint (f := f) x₀ hx₀) n) ∧
      IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ n).map
          (rationalPointStalkAction (Profinite.continuousMapRingObj T)
            (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B)
            (S.act (Profinite.continuousMapRingObj T) B) x₀ hx₀ σ))

/-- At finite levels, the stalk cohomology of the nearby and vanishing cycles of a bounded
constructible input at the lift of a rational point is finite, with a continuous action of the
whole arithmetic Galois group. For the vanishing cycles the action is that of a compatible
system of maps on the chosen cones (`VanishingCyclesMaps.IsSystem`), the same for all finite
coefficient rings and all inputs. -/
def FiniteNearbyVanishingStalkActionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
        [Finite T], IsUnit (ringChar k : T) →
      ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj (Profinite.continuousMapRingObj T) X))),
        boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B →
      ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
        (n : ℤ),
        Finite (nearbyStalkCohomology (Profinite.continuousMapRingObj T)
          (ι := endStrictRingHom k) f B (rationalStrictChartPoint (f := f) x₀ hx₀) n) ∧
        IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
          (DerivedCategory.homologyFunctor _ n).map
            (rationalNearbyStalkAction (Profinite.continuousMapRingObj T) B x₀ hx₀ σ))) ∧
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f,
      S.IsSystem ∧ IsFiniteVanishingStalkContinuous S

/-- The integral stalk cohomology of the nearby and vanishing cycles of a derived complete bounded
constructible input is finitely generated, and the rational stalk cohomology of a bounded
constructible `ℚ̄_ℓ`-input is a continuous ℓ-adic representation of the whole arithmetic Galois
group defined over a finite extension of `ℚ_ℓ`. For the vanishing cycles the action is that of
one compatible system of maps on the chosen cones, which is also continuous at finite levels. -/
def AdicNearbyVanishingStalkStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
      ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))),
      (∀ (L : PadicAlgCl.FiniteIntermediateField ℓ)
          (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
            (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X))),
        derivedCompleteIntegers ℓ L X B →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X) B →
        ∀ n : ℤ,
          Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ L.1))
            (nearbyStalkCohomology (Profinite.padicIntegersRingObj ℓ L.1)
              (ι := endStrictRingHom k) f B (rationalStrictChartPoint (f := f) x₀ hx₀) n) ∧
          Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ L.1))
            (pointStalkCohomology (Profinite.padicIntegersRingObj ℓ L.1) f
              (vanishingCycles (Profinite.padicIntegersRingObj ℓ L.1) (ι := endStrictRingHom k) f B)
              (rationalStrictChartPoint (f := f) x₀ hx₀) n)) ∧
      ∀ K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)),
        boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K →
        ∀ n : ℤ, IsContinuousFiniteModelStalk ℓ
          (nearbyStalkCohomology (Profinite.padicAlgClRingObj ℓ)
            (ι := endStrictRingHom k) f K (rationalStrictChartPoint (f := f) x₀ hx₀) n)
          (fun σ : Gal(endGenericClosure k/endField k) =>
            (DerivedCategory.homologyFunctor _ n).map
              (rationalNearbyStalkAction (Profinite.padicAlgClRingObj ℓ) K x₀ hx₀ σ))) ∧
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f,
      S.IsSystem ∧ IsFiniteVanishingStalkContinuous S ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
        ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
          (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
            (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))),
          boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K →
          ∀ n : ℤ, IsContinuousFiniteModelStalk ℓ
            (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f
              (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) f K)
              (rationalStrictChartPoint (f := f) x₀ hx₀) n)
            (fun σ : Gal(endGenericClosure k/endField k) =>
              (DerivedCategory.homologyFunctor _ n).map
                (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
                  (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) f K)
                  (S.act (Profinite.padicAlgClRingObj ℓ) K) x₀ hx₀ σ))

end Langlands.Henniart.Laumon
