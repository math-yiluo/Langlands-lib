import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseLift
import Langlands.Correspondence.Laumon.FourierFiniteCycleStalks

/-!
# The inputs of the phase at infinity of the transform at the origin

`LocalFourierFiniteTargetPhaseLiftStatement` identifies, for a nontrivial additive character
`ψ ≠ 1` and a family `K` of perverse complexes on the affine line whose transforms
`K' = 𝓕ψ(K)` have zero stalk at the origin, the monodromy of `𝓗⁻¹(K')|η₀` with Laumon's local
Fourier transform `F^(∞,0')` of `𝓗⁻¹(K)|η_∞`, naturally in the input (Laumon 1987, (2.3.2),
Proposition (2.3.2.1) (iii), printed pp. 159–160, and Lemme (2.4.2.1) (ii), printed p. 162).
The argument passes through four identifications:

1. the monodromy of `𝓗⁻¹(K')|η₀` is degree `-1` of the stalk at `s̄` of the nearby cycles
   `Ψ(K'|S₀)` on the henselian trait `S₀` of the dual line at the origin (SGA 7 XIII (2.1.4));
2. when the stalk of `K'` at the origin vanishes, the map `Ψ ⟶ Φ` of the specialization triangle
   (SGA 7 XIII (1.4.2.2)) is invertible at `s̄`;
3. `R⁻¹Φ_{η̄}(K')` is the stalk at `(∞, s̄)` of the vanishing cycles of the shifted extended kernel
   (`FourierFiniteVanishingCyclesStatement`, Proposition (2.3.2.1) (iii), which rests on the
   exchange of vanishing cycles with proper direct image, SGA 7 XIII (2.1.7.1));
4. that stalk is `F^(∞,0')(V)` for every `V` with `K|η_∞ ≅ V[1]` (Lemme (2.4.2.1) (ii)), and a
   perverse `K` has such a representative with `V = 𝓗⁻¹(K)|η_∞`, naturally in `K`.

This module formulates the natural forms of steps 1 and 4 that a lift of a functor needs, and
states the implication from those inputs and `FourierFiniteVanishingCyclesStatement` to the
target. Step 2 follows from the specialization triangle after taking the geometric special
stalk.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Maps

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The map of stalks at `s̄` of the nearby cycles `Ψ(M|_{S_0})` on the identity chart of the
henselian trait `S_0` at the origin of the dual line induced by a morphism `g : M ⟶ M'` of
complexes on the line, as a map of stalk coefficient complexes. -/
abbrev finiteTargetNearbyStalkMap {M M' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : M ⟶ M') :=
  pointComplexMap Λ (L((finiteFourierTargetPoint k)^*⟦Λ⟧).map
    (((traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).nearbyCycles Λ).map
      (L((strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))^*⟦Λ⟧).map
        (L((finiteFourierTargetTrait k k (0 : k))^*⟦Λ⟧).map
          ((boundedConstructible _).ι.map g)))))

/-- The map of stalks at `(∞, s̄)` of the vanishing cycles of the shifted extended kernels on the
strict finite chart at the origin induced by a morphism `g : K ⟶ K'` of inputs and the maps
`Φ(-)` of a system `S`, as a map of stalk coefficient complexes. -/
abbrev finiteFourierOriginChartStalkMap [Fintype k] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :=
  pointComplexMap Λ (L((finiteFourierInfinityStrictPoint k (0 : k))^*⟦Λ⟧).map
    (S.map Λ (L((strictChartProjection (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k)
        (finiteFourierTargetTrait k k (0 : k))))^*⟦Λ⟧).map
      (finiteFourierChartKernelMap ℓ ψ (0 : k) g))))

end Maps

section Statements

/-- **The generic monodromy at the origin of the dual line is the nearby stalk, naturally**
(SGA 7 XIII (2.1.4); Laumon 1987, (2.3.2), printed p. 159). Let `k` be a finite
field, `ℓ ≠ char k` a prime and `n` an integer. There are linear isomorphisms, for every bounded
constructible complex `M` on the line, between the monodromy representation of `(𝓗ⁿ M)|η₀` on
the punctured trait at the origin and degree `n` of the stalk at `s̄` of the nearby cycles
`Ψ(M|_{S_0})` on the henselian trait `S_0` at the origin. They intertwine the monodromy action
with the arithmetic Galois action on the nearby cycles, and they are natural in `M`: the stalk
map of `(𝓗ⁿ g)|η₀` corresponds to the map of nearby stalks induced by `g`. -/
def FiniteTargetOriginMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (n : ℤ),
    ∃ θ : ∀ M : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
            ((lineEndCohomologyFunctor k ℓ .zero n).obj M) ≃ₗ[PadicAlgCl ℓ]
          (localFourierStalkScalars ℓ).obj (finiteTargetNearbyStalkCohomology ℓ (0 : k) M n),
      (∀ M, IsLocalFourierStalkIdentification ℓ
        (fun σ => (DerivedCategory.homologyFunctor _ n).map
          (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
            (chartNearbyCycles (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
              (𝟙 (Spec (.of (endRing k)))) (finiteTargetTraitComplex ℓ (0 : k) M))
            (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
              (finiteTargetTraitComplex ℓ (0 : k) M))
            (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
          ((lineEndCohomologyFunctor k ℓ .zero n).obj M)) (θ M)) ∧
      ∀ (M M' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (g : M ⟶ M') x,
        θ M' (lisseStalkMap ℓ (endField k) (endGenericClosure k)
            ((lineEndCohomologyFunctor k ℓ .zero n).map g) x) =
          ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
            (finiteTargetNearbyStalkMap ℓ g))).hom (θ M x)

/-- **Laumon's Lemme (2.4.2.1) (ii) at the stalk, naturally** (Laumon 1987, Lemme (2.4.2.1),
printed p. 162; the pullback comparison of vanishing cycles, SGA 7 XIII (2.1.7.2), printed
p. 101, in its weakly étale form `nonempty_vanishingCyclesPullbackIso`). Let `k` be a finite field,
`ℓ ≠ char k` a prime and `ψ` an additive character. For every compatible system `S` on the
strict finite chart at the origin of the dual line and every local system `T`, there are
isomorphisms, for every complex `K` on the source line and every representative
`L(q)^* K ≅ V[1]` of a lisse `V` on `η_∞`, between degree `-1` of the stalk at `(∞, s̄)` of the
vanishing cycles of the shifted extended kernel of `K` and `F^(∞,0')(V)`. They intertwine the
arithmetic action of `S` with that of `T`, and they are natural: for morphisms `g : K ⟶ K'` and
`h : V ⟶ V'` compatible with the representatives, the map of stalks induced by `g` and `S`
corresponds to the map of local transforms induced by `h` and `T`. -/
def LocalFourierInfinityZeroNaturalStalkStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    (T : LocalFourierSystem k), S.IsSystem →
    ∃ d : ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
        (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)),
        LocalFourierRepresentative ℓ K V .infinityZero →
        (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
          (fourierTraitProjection (finiteFourierProjection k)
            (finiteFourierTargetTrait k k (0 : k)))
          (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
          (finiteFourierInfinityStrictPoint k (0 : k)) (-1) ≅ localFourierInfinityZero ℓ ψ V),
      (∀ K V (e : LocalFourierRepresentative ℓ K V .infinityZero) σ,
        (DerivedCategory.homologyFunctor _ (-1)).map
            (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
              (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
              (S.act (Profinite.padicAlgClRingObj ℓ) (finiteFourierChartKernel ℓ ψ (0 : k) K))
              (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k))
              σ) ≫ (d K V e).hom =
          (d K V e).hom ≫ localFourierInfinityZeroAction ℓ ψ T V σ) ∧
      ∀ (K K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
        (V V' : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
        (e : LocalFourierRepresentative ℓ K V .infinityZero)
        (e' : LocalFourierRepresentative ℓ K' V' .infinityZero) (g : K ⟶ K') (h : V ⟶ V'),
        L((puncturedEndToLine k .infinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
            ((boundedConstructible _).ι.map g) ≫ (show _ ≅ _ from e').hom =
          (show _ ≅ _ from e).hom ≫
            (shiftFunctor _ (1 : ℤ)).map (localFourierLisseInputMap ℓ (e := .infinity) h) →
        (DerivedCategory.homologyFunctor _ (-1)).map
            (finiteFourierOriginChartStalkMap ℓ ψ S g) ≫ (d K' V' e').hom =
          (d K V e).hom ≫ localFourierStalkMap ℓ ψ .infinityZero T
            (localFourierLisseInputMap ℓ (e := .infinity) h)

/-- **The natural representative at infinity of a perverse family** (Laumon 1987, (2.4.2) and
the proof of (2.3.2.1), printed pp. 160–162; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2),
printed p. 102). Let `K` be a functor to bounded constructible complexes on the affine line all
of whose values have perverse Weil realization. The restriction of `K` to the punctured trait
`η_∞` is naturally isomorphic to the degree-zero complex of the lisse sheaf `𝓗⁻¹(K)|η_∞`, shifted
by `[1]`. -/
def CurvePerverseInfinityRepresentativeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (C : Type v) [Category.{w} C]
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) →
    Nonempty (K ⋙ (boundedConstructible _).ι ⋙
        L((puncturedEndToLine k .infinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧) ≅
      K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1) ⋙
        lisseComplexFunctor ℓ (puncturedEnd k .dualInfinity) ⋙ (boundedConstructible _).ι ⋙
        shiftFunctor _ (1 : ℤ))

/-- **Reduction of the phase at infinity of the transform at the origin to its inputs**: the
comparison of vanishing cycles at a finite target point (`FourierFiniteVanishingCyclesStatement`),
the natural generic monodromy at the origin (`FiniteTargetOriginMonodromyStatement`), the natural
stalk form of Lemme (2.4.2.1) (ii) (`LocalFourierInfinityZeroNaturalStalkStatement`) and the
natural representative at infinity (`CurvePerverseInfinityRepresentativeStatement`) imply
`LocalFourierFiniteTargetPhaseLiftStatement`. -/
def LocalFourierFiniteTargetPhaseReductionStatement : Prop :=
  FourierFiniteVanishingCyclesStatement.{u} → FiniteTargetOriginMonodromyStatement.{u} →
    LocalFourierInfinityZeroNaturalStalkStatement.{u} →
    CurvePerverseInfinityRepresentativeStatement.{u, v, w} →
      LocalFourierFiniteTargetPhaseLiftStatement.{u, v, w}

end Statements

end Langlands.Henniart.Laumon
