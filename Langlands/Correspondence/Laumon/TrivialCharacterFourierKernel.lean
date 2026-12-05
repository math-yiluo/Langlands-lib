import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorDescent
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenLowerShriekBaseChange

/-!
# The Fourier kernel of the trivial character

For the trivial character `ψ = 1` the Artin–Schreier sheaf `L_1(f)` of any function `f` is the
constant sheaf: the Artin–Schreier cover splits off the summand of the trivial character as the
regular module (`nonempty_iso_regular_condensedArtinSchreierSheafOf_one`). Hence the arithmetic
Fourier kernel `L_1(xx')` on `A × A'` is the unit (`arithmeticFourierKernelOneIso`), and the
complex `B_K = j_!(pr^*K ⊗ L_1(xx'))` on `D × A'` of Laumon (2.3.2.1)(iii) is the pullback
`q^*(j₀_! K)` of the extension by zero `j₀_! K` of `K` along `A ↪ D`, where
`q : D × A' ⟶ D` is the projection to the source projective line
(`fourierKernelZeroExtensionOneIso`). The last step is base change for extension by zero along
the Cartesian square formed by `A × A' ↪ D × A'` and `A ↪ D`
(`isPullback_fourierSourceLineProjection`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section ArtinSchreier

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k] [Invertible (Fintype.card k : MonObj.Γ Λ)]

set_option maxHeartbeats 600000 in
/-- **The Artin–Schreier sheaf of the trivial character is constant**: for a scheme `X` over a
finite field `k`, a function `f` on `X` and a coefficient ring object `Λ` in which the order of
`k` is invertible, the Artin–Schreier sheaf `L_1(f)` of the trivial character is isomorphic to the
regular module `Λ_X`. -/
theorem nonempty_iso_regular_condensedArtinSchreierSheafOf_one (X : Scheme.{u})
    [X.Over (Spec (.of k))] (ψ : AddChar k (MonObj.Γ Λ)) (hψ : ψ = 1) (f : Γ(X, ⊤)) :
    Nonempty (Mod.regular (condensedRingObj Λ X) ≅ condensedArtinSchreierSheafOf Λ k X ψ f) := by
  subst hψ
  let : CommRing (MonObj.Γ Λ) := inferInstance
  obtain ⟨_, _, ⟨em⟩, ⟨ei⟩, _⟩ := condensedArtinSchreier_properties_of_projectors Λ k
    (condensedArtinSchreierProjector_evaluation Λ k)
    (fun χ χ' ↦ (condensedArtinSchreierProjector_products Λ k χ χ').1)
    (condensedArtinSchreierProjector_products Λ k 1 1).2
    X 1 1 f
  have hm : (1 : AddChar k (MonObj.Γ Λ)) * 1 = 1 := by
    ext a
    simp only [AddChar.one_apply, mul_one]
  have hi : (1 : AddChar k (MonObj.Γ Λ))⁻¹ = 1 := by rfl
  rw [hm] at em
  rw [hi] at ei
  exact ⟨ei.symm ≪≫ em⟩

end ArtinSchreier

section Kernel

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fact (ringChar k ≠ ℓ)] in
/-- The order of a finite field is a unit in the constant sections of `ℚ̲̄_ℓ`. -/
theorem isUnit_card_padicAlgClRingObj :
    IsUnit (Fintype.card k : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  have h : IsUnit (Fintype.card k : PadicAlgCl ℓ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [map_natCast] using h.map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The condensed character attached to the trivial character is trivial. -/
theorem condensedFourierCharacter_one : condensedFourierCharacter k ℓ 1 = 1 := by
  ext a
  simp [condensedFourierCharacter]

/-- **The Fourier kernel of the trivial character is the unit**: `L_1(xx') ≅ ℚ̄_ℓ` on
`A × A'`, as bounded constructible complexes. -/
def arithmeticFourierKernelOneIso : arithmeticFourierKernel k ℓ 1 ≅ 𝟙_ _ :=
  letI := (isUnit_card_padicAlgClRingObj k ℓ).invertible
  letI : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) :=
    ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  (ObjectProperty.fullyFaithfulι _).preimageIso
    ((DerivedCategory.singleFunctor _ 0).mapIso
        (nonempty_iso_regular_condensedArtinSchreierSheafOf_one Λ k _
          (condensedFourierCharacter k ℓ 1) (condensedFourierCharacter_one k ℓ)
          (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))).some.symm ≪≫
      DerivedCategory.singleFunctorObjUnitIso _)

end Kernel

section Projection

variable (k : Type u) [Field k]

/-- The projection `q : D × A' ⟶ D` of the scheme of the compactification
`fourierProjectionCompactification k`, the projective line over `A'`, to the source projective
line `D = ℙ¹_k`: the base change of the projective line along `A' ⟶ Spec k`. -/
abbrev fourierSourceLineProjection :
    (fourierProjectionCompactification k).overObj (f := fourierSecondProjection k) ⟶
      fourierDualCompletion k :=
  Scheme.overProjectiveLineMap (fourierLineStructure k)

/-- The open immersion `A × A' ↪ D × A'` and the open immersion `A ↪ D` form a Cartesian square
with the first projection `A × A' ⟶ A` and the projection `q : D × A' ⟶ D`. -/
theorem isPullback_fourierSourceLineProjection :
    IsPullback (fourierFirstProjection k)
      ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k))
      (fourierDualChart k) (fourierSourceLineProjection k) := by
  apply IsPullback.of_map_of_faithful (F := Over.forget _)
  change IsPullback (affinePlane.fst k)
    ((fourierPlaneIsoRelativeLine k).hom ≫ ProjectiveLine.affineChart (affineLine k))
    (ProjectiveLine.affineChart (Spec (.of k)))
    (ProjectiveSpace.map (ULift.{u} (Fin 2)) (affineLine k ↘ Spec (.of k)))
  refine (affineTraceChart_isPullback (affineLine k ↘ Spec (.of k))).of_iso
    (fourierPlaneIsoRelativeLine k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    exact ((AffineSpace.isPullback_map (n := PUnit.{u + 1})
      (affineLine k ↘ Spec (.of k))).isoPullback_hom_fst).symm
  · simp
  · simp
  · simp

end Projection

section ZeroExtension

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- Tensoring with an object isomorphic to the unit is isomorphic to the identity functor. -/
def tensorRightIsoIdOfIsoUnit {C : Type*} [Category C] [MonoidalCategory C] {W : C}
    (e : W ≅ 𝟙_ C) : tensorRight W ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ whiskerLeftIso X e ≪≫ ρ_ X) (fun {X Y} φ ↦ by
    change φ ▷ W ≫ Y ◁ e.hom ≫ (ρ_ Y).hom = (X ◁ e.hom ≫ (ρ_ X).hom) ≫ φ
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc])

/-- **The extended kernel of the trivial character is pulled back from the source line**:
`B_K = j_!(pr^*K ⊗ L_1(xx')) ≅ q^*(j₀_! K)` on `D × A'`, functorially in `K`, where
`j₀ : A ↪ D` is the standard chart and `q : D × A' ⟶ D` the projection. -/
def fourierKernelZeroExtensionOneIso :
    fourierKernelZeroExtension k ℓ 1 ≅
      boundedConstructibleOpenImmersionLowerShriek Λ ℓ (fourierDualChart k) ⋙
        boundedConstructibleUpperStar Λ ℓ (fourierSourceLineProjection k) :=
  Functor.isoWhiskerLeft (boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k))
      (Functor.isoWhiskerRight (tensorRightIsoIdOfIsoUnit (arithmeticFourierKernelOneIso k ℓ))
          (boundedConstructibleOpenImmersionLowerShriek Λ ℓ
            ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k))) ≪≫
        Functor.leftUnitor _) ≪≫
    (boundedConstructibleOpenImmersionLowerShriekBaseChangeIso' Λ ℓ
      (isPullback_fourierSourceLineProjection k)).symm

end ZeroExtension

end Langlands.Henniart.Laumon
