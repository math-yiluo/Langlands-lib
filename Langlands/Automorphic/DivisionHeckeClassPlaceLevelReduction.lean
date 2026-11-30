import Langlands.Automorphic.DivisionHeckeClassPlaceLevelStatement
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement
import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof

/-! # Levels at the places of `Ω` for the Hecke class from levels for prescribed components

The module proves the conditional reduction `DivisionHeckeClassPlaceLevelReductionStatement`:
the existence, at every place `v ∈ Ω`, of one open level `U ≤ G'(E_v)` for all members of the
Hecke class of a cuspidal representation of `GL_n` on the units `G'` of a central division algebra
(`DivisionHeckeClassPlaceLevelStatement`) follows from the same assertion for the irreducible
summands of `L²([G'])` with prescribed spherical Hecke characters off `Ω` and a prescribed
archimedean component (`DivisionOutsideComponentsPlaceLevelStatement`, after
Deligne–Kazhdan–Vignéras 1984, B.1.e, Corollary). The premise is stated in its module and proved
neither there nor here.

The prescribed data are read off one member `T₀` of the Hecke class: its spherical Hecke
characters, which are those of the cuspidal representation, and an irreducible
`GL_n(E_∞)`-constituent `W₀` of the closure `V_S`, transported to `G'(E_∞)` by the archimedean
chart. The archimedean isotypy of `V_S` (`cuspidalRealizationArchimedeanIsotypic`) shows that every
member of the Hecke class contains an isometric copy of `W₀`. See
`DivisionHeckeClassPlaceLevelReduction.md`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

/-- **The reduction of the levels at the places of `Ω` to prescribed components**: the
proposition that `DivisionOutsideComponentsPlaceLevelStatement` (one open level at each place of
`Ω` for the irreducible summands of `L²([G'])` with prescribed spherical Hecke characters off `Ω`
and prescribed archimedean component) implies `DivisionHeckeClassPlaceLevelStatement` (one open
level at each place of `Ω` for the irreducible members of the Hecke class of a cuspidal
representation of `GL_n`). -/
def DivisionHeckeClassPlaceLevelReductionStatement : Prop :=
  DivisionOutsideComponentsPlaceLevelStatement → DivisionHeckeClassPlaceLevelStatement

local instance divisionPlaceLevelReductionGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance divisionPlaceLevelReductionGeneralLinearLocallyOfFiniteType (F : Type) [Field F]
    (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

local instance divisionPlaceLevelReductionRationalAddCommGroup (F : Type) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance divisionPlaceLevelReductionContinuousAddCommGroup (F : Type) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance divisionPlaceLevelReductionSmoothAddCommGroup (F : Type) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance divisionPlaceLevelReductionFormsAddCommGroup (F : Type) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance divisionPlaceLevelReductionStableAddCommGroup (F : Type) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
local instance divisionPlaceLevelReductionRealizationAddCommGroup (F : Type) [Field F]
    [NumberField F] (n : ℕ) (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionPlaceLevelReductionUnitsIsAffine {k B : Type} [Field k] [Ring B]
    [Algebra k B] {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionPlaceLevelReductionUnitsSmooth {k B : Type} [Field k] [Ring B]
    [Algebra k B] {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- The premise of `DivisionHeckeClassPlaceLevelReductionStatement` gives the level at one place
`v ∈ Ω` for fixed data `E, r, S, A, Ω, s, sInf`. -/
theorem exists_placeLevel_of_outsideComponents
    {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {r : ℕ}
    {S : CuspidalOperatorRealization E r} {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
    (hO : DivisionOutsideComponentsPlaceLevelStatement)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) (hcen : Algebra.IsCentral E A)
    (hrank : Module.finrank E A = (r + 1) ^ 2) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    {Ω : Finset (Langlands.Global.FinitePlace E)}
    (hΩ : ∀ v ∈ Ω, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v)))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    {v : Langlands.Global.FinitePlace E} (hv : v ∈ Ω) :
    ∃ U : Subgroup (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v)),
      IsOpen (U : Set (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))) ∧
      ∀ T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T →
        IsInHeckeClass hG' S Ω s sInf T →
        ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
          RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG'
            (AdelicGroupPoints.ofPlace E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v) b) x = x := by
  by_cases hne : ∃ T₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
      IsInHeckeClass hG' S Ω s sInf T₀
  swap
  · exact ⟨⊤, isOpen_univ, fun T _ hTS => (hne ⟨T, hTS⟩).elim⟩
  refine hne.elim fun T₀ hT₀ => ?_
  refine hT₀.2.elim fun W₀ hW₀ => ?_
  have hW₀S := hW₀.1
  have hW₀irr := hW₀.2.1
  have : CompleteSpace W₀ := hW₀irr.1.completeSpace_coe
  choose χ₀ hχ₀ using hT₀.1
  let σ : Representation ℂ (InfiniteAdelicGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) W₀ :=
    (invariantSubspaceAction _ hW₀irr.2.2.1).comp (infiniteChart sInf).toMonoidHom
  have hσ : Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤ :=
    (isIrreducibleSubrepresentation_comp_iff _ (infiniteChart sInf).toMonoidHom
      (infiniteChart sInf).surjective).mpr
      (isIrreducibleSubrepresentation_invariantSubspaceAction _ hW₀irr)
  refine (hO E r A hcen hrank hdiv hG' Ω hΩ s χ₀ W₀ σ hσ v hv).elim fun U hU => ?_
  refine ⟨U, hU.1, fun T hT hTS => hU.2 T hT ?_ ?_⟩
  · intro p hp
    refine (hTS.1 p hp).elim fun χ hχ => ?_
    have e : χ = χ₀ p hp := hasSphericalHeckeCharacterOn_unique hχ.2 (hχ₀ p hp).2
    subst e
    exact hχ.1
  · refine hTS.2.elim fun W hW => ?_
    refine hW.2.2.elim fun f hf => ?_
    refine (cuspidalRealizationArchimedeanIsotypic E r S hS W₀ W hW₀S hW.1 hW₀irr
      hW.2.1).elim fun u hu => ?_
    refine ⟨f.comp u.toLinearIsometry, fun x => hf.1 (u x), fun g x => ?_⟩
    have h1 := hu (infiniteChart sInf g) x (σ g x) rfl
    have h2 := hf.2 (infiniteChart sInf g) (u x) (u (σ g x)) h1
    exact h2.trans
      (LinearMap.congr_fun (divisionL2InfiniteAction_infiniteChart hG' sInf g) (f (u x)))

/-- **Levels at the places of `Ω` for the Hecke class from levels for prescribed components**:
the proof of `DivisionHeckeClassPlaceLevelReductionStatement`. -/
theorem divisionHeckeClassPlaceLevelReduction :
    DivisionHeckeClassPlaceLevelReductionStatement := by
  intro hO E _ _ _ r S hS A _ _ _ hcen hrank hdiv hG' Ω hΩ s sInf v hv
  exact exists_placeLevel_of_outsideComponents hO hS hcen hrank hdiv hG' hΩ s sInf hv

end Langlands.Automorphic.DivisionHeckeClass
