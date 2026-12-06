import Langlands.Correspondence.Laumon.InfiniteFourierGenericSectionsLinear
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs

/-!
# The generic monodromy at `∞'` of a Fourier transform is its nearby stalk

For the restriction of the compactified Fourier transform of `K` to the henselian trait at `∞'`,
the stalk at the closed point of the nearby cycles on the identity chart is identified with the
generic monodromy `W` at `∞'` (the stalk of `𝓗ⁿ(FTψ K)` of the affine transform pulled back to
the punctured trait), by a `ℚ̄_ℓ`-linear isomorphism carrying the monodromy action of `W` to the
arithmetic stalk action (`infiniteFourierTargetMonodromy`, SGA 7 XIII (2.1.4); Laumon 1987,
(2.3.3.1)).

Both sides are identified with the morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic
fibre of the identity chart, `B` the restriction of the compactified transform to the trait: the
nearby stalk by
`genericToNearbyStalkHom` and `pointSectionsHomEquiv`, the generic monodromy by
`genericToStrictGenericHom`, `strictGenericToFourierHom` and `infiniteFourierMonodromyHom`. Each
identification is bijective and additive, carries the precomposition with the multiplication by
`c ∈ ℚ̄_ℓ` to the multiplication by `c`, and carries the arithmetic action on the geometric generic
fibre to the action on its target.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))


section Abstract

/-! ### Linear equivalences from two parametrizations -/

variable {R H V N : Type*} [Semiring R] [Add H] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N]

/-- For bijections `Ψ : H → V` and `Φ : H → N` that are additive and carry an operation `s c` on
`H` to the multiplication by `c`, the linear equivalence `Φ ∘ Ψ⁻¹ : V ≃ₗ N`. -/
def linearEquivOfBijectivePair (s : R → H → H) {Ψ : H → V} {Φ : H → N}
    (hΨ : Function.Bijective Ψ) (hΦ : Function.Bijective Φ)
    (hΨa : ∀ w w', Ψ (w + w') = Ψ w + Ψ w') (hΦa : ∀ w w', Φ (w + w') = Φ w + Φ w')
    (hΨs : ∀ c w, Ψ (s c w) = c • Ψ w) (hΦs : ∀ c w, Φ (s c w) = c • Φ w) : V ≃ₗ[R] N where
  toFun v := Φ ((Equiv.ofBijective Ψ hΨ).symm v)
  invFun y := Ψ ((Equiv.ofBijective Φ hΦ).symm y)
  map_add' v v' := by
    obtain ⟨w, rfl⟩ := hΨ.2 v
    obtain ⟨w', rfl⟩ := hΨ.2 v'
    simp only [← hΨa, Equiv.ofBijective_symm_apply_apply, hΦa]
  map_smul' c v := by
    obtain ⟨w, rfl⟩ := hΨ.2 v
    simp only [← hΨs, Equiv.ofBijective_symm_apply_apply, hΦs, RingHom.id_apply]
  left_inv v := by
    obtain ⟨w, rfl⟩ := hΨ.2 v
    simp only [Equiv.ofBijective_symm_apply_apply]
  right_inv y := by
    obtain ⟨w, rfl⟩ := hΦ.2 y
    simp only [Equiv.ofBijective_symm_apply_apply]

theorem linearEquivOfBijectivePair_apply (s : R → H → H) {Ψ : H → V} {Φ : H → N}
    (hΨ : Function.Bijective Ψ) (hΦ : Function.Bijective Φ)
    (hΨa : ∀ w w', Ψ (w + w') = Ψ w + Ψ w') (hΦa : ∀ w w', Φ (w + w') = Φ w + Φ w')
    (hΨs : ∀ c w, Ψ (s c w) = c • Ψ w) (hΦs : ∀ c w, Φ (s c w) = c • Φ w) (w : H) :
    linearEquivOfBijectivePair s hΨ hΦ hΨa hΦa hΨs hΦs (Ψ w) = Φ w :=
  congrArg Φ (Equiv.ofBijective_symm_apply_apply Ψ hΨ w)

/-- `Φ ∘ Ψ⁻¹` intertwines maps `ρ` on `V` and `α` on `N` that correspond under `Ψ` and `Φ` to a
common map `A` on `H`. -/
theorem linearEquivOfBijectivePair_intertwine (s : R → H → H) {Ψ : H → V} {Φ : H → N}
    (hΨ : Function.Bijective Ψ) (hΦ : Function.Bijective Φ)
    (hΨa : ∀ w w', Ψ (w + w') = Ψ w + Ψ w') (hΦa : ∀ w w', Φ (w + w') = Φ w + Φ w')
    (hΨs : ∀ c w, Ψ (s c w) = c • Ψ w) (hΦs : ∀ c w, Φ (s c w) = c • Φ w)
    (A : H → H) (ρ : V → V) (α : N → N) (hΨA : ∀ w, Ψ (A w) = ρ (Ψ w))
    (hΦA : ∀ w, Φ (A w) = α (Φ w)) (v : V) :
    linearEquivOfBijectivePair s hΨ hΦ hΨa hΦa hΨs hΦs (ρ v) =
      α (linearEquivOfBijectivePair s hΨ hΦ hΨa hΦa hΨs hΦs v) := by
  obtain ⟨w, rfl⟩ := hΨ.2 v
  rw [← hΨA, linearEquivOfBijectivePair_apply, linearEquivOfBijectivePair_apply, hΦA]

end Abstract

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "x₀" => finiteFourierTargetPoint k
local notation "j₀" => fourierStrictGenericPoint k
local notation "g∞" => fourierStrictTargetMap (infiniteFourierTargetTrait k)
set_option quotPrecheck false in
local notation "C∞" => ((compactifiedArithmeticFourier ℓ ψ).obj K).obj
set_option quotPrecheck false in
local notation "B∞" => infiniteFourierTargetComplex ℓ ψ K
set_option quotPrecheck false in
local notation "G∞[" n "]" =>
  infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n

/-- The morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre of the identity chart,
for `B` the restriction of the compactified transform to the trait at `∞'`. -/
abbrev InfiniteFourierGenericSections (n : ℤ) : Type (u + 1) :=
  schemeSectionsUnit Λℓ (M₀).generic n ⟶ L(((M₀).ε)^*⟦Λℓ⟧).obj (strictChartPullback Λℓ ι₀ f₀ B∞)

/-- The multiplication by `c ∈ ℚ̄_ℓ` on `InfiniteFourierGenericSections`: precomposition with the
multiplication by `c` on `Lπ^*(Λ[-n])`. -/
def infiniteFourierGenericSmul (n : ℤ) (c : PadicAlgCl ℓ)
    (w : InfiniteFourierGenericSections ℓ ψ K n) : InfiniteFourierGenericSections ℓ ψ K n :=
  L((toSpecZ (M₀).generic)^*⟦Λℓ⟧).map ((shiftFunctor _ (-n)).map
    ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) ≫ w

/-- The arithmetic action of `σ` on `InfiniteFourierGenericSections`: restriction along the
automorphism `g_σ` of the geometric generic fibre followed by the transport
`traitNearbyGenericTransport`. -/
def infiniteFourierGenericAction (n : ℤ) (σ : Gal(endGenericClosure k/endField k))
    (w : InfiniteFourierGenericSections ℓ ψ K n) : InfiniteFourierGenericSections ℓ ψ K n :=
  schemeSectionsRestrict Λℓ
      (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic n w ≫
    traitNearbyGenericTransport Λℓ f₀ B∞ σ (strictRingGalois_comp_endStrictRingHom σ)

/-- From the geometric generic fibre to the generic monodromy at `∞'`. -/
def infiniteFourierGenericMonodromyHom (n : ℤ) (w : InfiniteFourierGenericSections ℓ ψ K n) :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G∞[n] :=
  infiniteFourierMonodromyHom ℓ ψ K n (strictGenericToFourierHom ℓ ψ K n
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w))

/-- From the geometric generic fibre to the nearby stalk. -/
def infiniteFourierGenericStalkHom (n : ℤ) (w : InfiniteFourierGenericSections ℓ ψ K n) :
    (localFourierStalkScalars ℓ).obj (pointStalkCohomology Λℓ f₀
      (infiniteFourierTargetNearbyCycles ℓ ψ K) x₀ n) :=
  (pointSectionsHomEquiv Λℓ n (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))).symm
    (genericToNearbyStalkHom Λℓ f₀ B∞ x₀ n w)

theorem bijective_infiniteFourierGenericMonodromyHom (n : ℤ) :
    Function.Bijective (infiniteFourierGenericMonodromyHom ℓ ψ K n) := by
  have h := (bijective_infiniteFourierMonodromyHom ℓ ψ K n).comp
    ((bijective_strictGenericToFourierHom ℓ ψ K n).comp
      (bijective_genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n))
  delta infiniteFourierGenericMonodromyHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso, infiniteFourierMonodromyHom,
    strictGenericToFourierHom, genericToStrictGenericHom] h

theorem bijective_infiniteFourierGenericStalkHom (n : ℤ) :
    Function.Bijective (infiniteFourierGenericStalkHom ℓ ψ K n) := by
  have h := (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))).symm.bijective.comp
    (bijective_genericToNearbyStalkHom Λℓ B∞ n)
  delta infiniteFourierGenericStalkHom
  exact_opaque [compactifiedArithmeticFourier,
    AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

theorem infiniteFourierGenericMonodromyHom_add (n : ℤ)
    (w w' : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericMonodromyHom ℓ ψ K n (w + w') =
      infiniteFourierGenericMonodromyHom ℓ ψ K n w +
        infiniteFourierGenericMonodromyHom ℓ ψ K n w' := by
  have h₁ := genericToStrictGenericHom_add Λℓ (infiniteFourierTargetTrait k) C∞ n w w'
  have h₂ := strictGenericToFourierHom_add ℓ ψ K n
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w)
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w')
  have h₃ := infiniteFourierMonodromyHom_add ℓ ψ K n
    (strictGenericToFourierHom ℓ ψ K n
      (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w))
    (strictGenericToFourierHom ℓ ψ K n
      (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w'))
  have h := ((congrArg (fun u => infiniteFourierMonodromyHom ℓ ψ K n
    (strictGenericToFourierHom ℓ ψ K n u)) h₁).trans
    (congrArg (infiniteFourierMonodromyHom ℓ ψ K n) h₂)).trans h₃
  delta infiniteFourierGenericMonodromyHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso, infiniteFourierMonodromyHom,
    strictGenericToFourierHom, genericToStrictGenericHom] h

theorem infiniteFourierGenericStalkHom_add (n : ℤ)
    (w w' : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericStalkHom ℓ ψ K n (w + w') =
      infiniteFourierGenericStalkHom ℓ ψ K n w + infiniteFourierGenericStalkHom ℓ ψ K n w' := by
  have h₁ := genericToNearbyStalkHom_add Λℓ f₀ B∞ x₀ n w w'
  have h₂ := map_add (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))).symm
    (genericToNearbyStalkHom Λℓ f₀ B∞ x₀ n w) (genericToNearbyStalkHom Λℓ f₀ B∞ x₀ n w')
  have h := (congrArg (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))).symm h₁).trans h₂
  delta infiniteFourierGenericStalkHom
  exact_opaque [compactifiedArithmeticFourier,
    AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

theorem infiniteFourierGenericMonodromyHom_smul (n : ℤ) (c : PadicAlgCl ℓ)
    (w : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericMonodromyHom ℓ ψ K n (infiniteFourierGenericSmul ℓ ψ K n c w) =
      c • infiniteFourierGenericMonodromyHom ℓ ψ K n w := by
  have h₁ := genericToStrictGenericHom_precomp Λℓ (infiniteFourierTargetTrait k) C∞ n
    ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) w
  have h₂ := strictGenericToFourierHom_precomp ℓ ψ K n
    (pointUnitScalar (F := endGenericClosure k) n (Profinite.PadicAlgCl.constRingHom ℓ c))
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w)
  have h₃ := infiniteFourierMonodromyHom_smul ℓ ψ K n c
    (strictGenericToFourierHom ℓ ψ K n
      (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w))
  have h := ((congrArg (fun u => infiniteFourierMonodromyHom ℓ ψ K n
    (strictGenericToFourierHom ℓ ψ K n u)) h₁).trans
    (congrArg (infiniteFourierMonodromyHom ℓ ψ K n) h₂)).trans h₃
  delta infiniteFourierGenericMonodromyHom infiniteFourierGenericSmul
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso, infiniteFourierMonodromyHom,
    strictGenericToFourierHom, genericToStrictGenericHom] h

theorem infiniteFourierGenericStalkHom_smul (n : ℤ) (c : PadicAlgCl ℓ)
    (w : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericStalkHom ℓ ψ K n (infiniteFourierGenericSmul ℓ ψ K n c w) =
      c • infiniteFourierGenericStalkHom ℓ ψ K n w := by
  have h₁ := genericToNearbyStalkHom_precomp Λℓ f₀ B∞ x₀ n
    ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) w
  have h₂ := pointSectionsHomEquiv_symm_precomp Λℓ n
    (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))
    (Profinite.PadicAlgCl.constRingHom ℓ c) (genericToNearbyStalkHom Λℓ f₀ B∞ x₀ n w)
  have h := (congrArg (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))).symm h₁).trans h₂
  delta infiniteFourierGenericStalkHom infiniteFourierGenericSmul
  exact_opaque [compactifiedArithmeticFourier,
    AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

theorem infiniteFourierGenericMonodromyHom_action (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (w : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericMonodromyHom ℓ ψ K n (infiniteFourierGenericAction ℓ ψ K n σ w) =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G∞[n]).representation σ
        (infiniteFourierGenericMonodromyHom ℓ ψ K n w) := by
  have h₁ := genericToStrictGenericHom_action Λℓ (infiniteFourierTargetTrait k) C∞ σ n w
  have h₂ := strictGenericToFourierHom_action ℓ ψ K σ n
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w)
  have h₃ := infiniteFourierMonodromyHom_fieldMonodromy ℓ ψ K n σ
    (strictGenericToFourierHom ℓ ψ K n
      (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) C∞ n w))
  have h := ((congrArg (fun u => infiniteFourierMonodromyHom ℓ ψ K n
    (strictGenericToFourierHom ℓ ψ K n u)) h₁).trans
    (congrArg (infiniteFourierMonodromyHom ℓ ψ K n) h₂)).trans h₃
  delta infiniteFourierGenericMonodromyHom infiniteFourierGenericAction
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso, infiniteFourierMonodromyHom,
    strictGenericToFourierHom, genericToStrictGenericHom] h

theorem infiniteFourierGenericStalkHom_action (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (w : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericStalkHom ℓ ψ K n (infiniteFourierGenericAction ℓ ψ K n σ w) =
      ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λℓ (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction Λℓ f₀ B∞) (Spec.map (CommRingCat.ofHom (endResidue k)))
          (Category.comp_id _) σ))).hom (infiniteFourierGenericStalkHom ℓ ψ K n w) := by
  have h := pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action Λℓ f₀ B∞ x₀ σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois (f := f₀)
      (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) n w
  delta infiniteFourierGenericStalkHom infiniteFourierGenericAction
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    genericToNearbyStalkHom, pointSectionsHomEquiv] h

/-- The identification of the generic monodromy at `∞'` with the nearby stalk. -/
def infiniteFourierTargetMonodromyEquiv (n : ℤ) :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G∞[n] ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (pointStalkCohomology Λℓ f₀
        (infiniteFourierTargetNearbyCycles ℓ ψ K) x₀ n) :=
  linearEquivOfBijectivePair (infiniteFourierGenericSmul ℓ ψ K n)
    (bijective_infiniteFourierGenericMonodromyHom ℓ ψ K n)
    (bijective_infiniteFourierGenericStalkHom ℓ ψ K n)
    (infiniteFourierGenericMonodromyHom_add ℓ ψ K n) (infiniteFourierGenericStalkHom_add ℓ ψ K n)
    (infiniteFourierGenericMonodromyHom_smul ℓ ψ K n)
    (infiniteFourierGenericStalkHom_smul ℓ ψ K n)

theorem isLocalFourierStalkIdentification_infiniteFourierTargetMonodromyEquiv (n : ℤ) :
    IsLocalFourierStalkIdentification ℓ
      (fun σ => (DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λℓ (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction Λℓ f₀ B∞) (Spec.map (CommRingCat.ofHom (endResidue k)))
          (Category.comp_id _) σ))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G∞[n])
      (infiniteFourierTargetMonodromyEquiv ℓ ψ K n) := fun σ v =>
  linearEquivOfBijectivePair_intertwine _ _ _ _ _ _ _ (infiniteFourierGenericAction ℓ ψ K n σ) _ _
    (infiniteFourierGenericMonodromyHom_action ℓ ψ K n σ)
    (infiniteFourierGenericStalkHom_action ℓ ψ K n σ) v

end Fourier

/-- **The generic monodromy at `∞'` of a Fourier transform is its nearby stalk on the identity
trait, Galois-equivariantly** (SGA 7 XIII (2.1.4); Laumon 1987, (2.3.3.1)). -/
theorem infiniteFourierTargetMonodromy : InfiniteFourierTargetMonodromyStatement.{u} := by
  intro k _ _ ℓ _ _ ψ K n
  exact ⟨infiniteFourierTargetMonodromyEquiv ℓ ψ K n,
    isLocalFourierStalkIdentification_infiniteFourierTargetMonodromyEquiv ℓ ψ K n⟩

end Langlands.Henniart.Laumon
