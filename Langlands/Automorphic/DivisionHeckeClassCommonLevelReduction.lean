import Langlands.Automorphic.DivisionHeckeClassCommonLevelStatement
import Langlands.Automorphic.DivisionHeckeClassPlaceLevelStatement
import Langlands.Automorphic.DivisionHeckeClassCommonLevelAssembly

/-! # A common level for the Hecke class on a division algebra from levels at the places of `Ω`

The module proves the conditional reduction `DivisionHeckeClassCommonLevelReductionStatement`:
the existence of one open level `L ≤ G'(𝔸_{E,f})` for all members of the Hecke class of a
cuspidal representation of `GL_n` on the units `G'` of a central division algebra
(`DivisionHeckeClassCommonLevelStatement`, adapted from Deligne–Kazhdan–Vignéras 1984, B.1.d–e)
follows from the existence, at every place `v ∈ Ω`, of one open level `U_v ≤ G'(E_v)` for all
members (`DivisionHeckeClassPlaceLevelStatement`, after DKV B.1.e, Corollary). The premise is
stated in its module and proved neither there nor here.

The proof applies `commonLevel_of_placeLevels` to the set of irreducible members of the Hecke
class: the spherical clause of `IsInHeckeClass` supplies the spherical vectors at the finite
places `p ∉ Ω`, and the premise supplies the levels at the places of `Ω`. See
`DivisionHeckeClassCommonLevelReduction.md`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

/-- **The reduction of the common level to levels at the places of `Ω`**: the proposition that
`DivisionHeckeClassPlaceLevelStatement` (one open level at each place of `Ω` for all members of
the Hecke class) implies `DivisionHeckeClassCommonLevelStatement` (one open level in
`G'(𝔸_{E,f})` for all members of the Hecke class). -/
def DivisionHeckeClassCommonLevelReductionStatement : Prop :=
  DivisionHeckeClassPlaceLevelStatement → DivisionHeckeClassCommonLevelStatement

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionLevelReductionUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionLevelReductionUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- The premise of `DivisionHeckeClassCommonLevelReductionStatement` gives the common level for
fixed data `E, r, S, A, Ω, s, sInf`. -/
theorem exists_commonLevel_of_placeLevelStatement
    {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {r : ℕ}
    {S : CuspidalOperatorRealization E r} {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
    (hP : DivisionHeckeClassPlaceLevelStatement)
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
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E)) :
    ∃ L : Subgroup (FiniteAdelicGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      IsOpen (L : Set (FiniteAdelicGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) ∧
      ∀ T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T →
        IsInHeckeClass hG' S Ω s sInf T →
        ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ L,
          RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG'
            (AdelicGroupPoints.ofFinite E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) b) x = x := by
  have hlevel := hP E r S hS A hcen hrank hdiv hG' Ω hΩ s sInf
  have key := commonLevel_of_placeLevels hG' Ω s
    {T | Langlands.Analysis.IsIrreducibleSubrepresentation
        (RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
          centralSplitTorusCharacter hG') T ∧
      IsInHeckeClass hG' S Ω s sInf T}
    (fun T hT => hT.1)
    (fun T hT p hp => (hT.2.1 p hp).imp fun χ h => h.1)
    (fun v hv => (hlevel v hv).elim fun U hU =>
      ⟨U, hU.1, fun T hT => hU.2 T hT.1 hT.2⟩)
  exact key.elim fun L hL => ⟨L, hL.1, fun T h1 h2 => hL.2 T ⟨h1, h2⟩⟩

/-- **A common level from levels at the places of `Ω`**: the proof of
`DivisionHeckeClassCommonLevelReductionStatement`. -/
theorem divisionHeckeClassCommonLevelReduction :
    DivisionHeckeClassCommonLevelReductionStatement := by
  intro hP E _ _ _ r S hS A _ _ _ hcen hrank hdiv hG' Ω hΩ s sInf
  exact exists_commonLevel_of_placeLevelStatement hP hS hcen hrank hdiv hG' hΩ s sInf

end Langlands.Automorphic.DivisionHeckeClass
