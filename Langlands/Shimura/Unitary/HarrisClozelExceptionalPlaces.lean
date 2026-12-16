import Langlands.Shimura.Unitary.HarrisClozelSpectralLevels

/-! # Common exceptional primes for the comparison spectra -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}

open Langlands.Automorphic.Unramified.WeakInduction Langlands.TraceFormula
open Langlands.JacquetLanglands
open scoped NumberField
local notation "Gd" => divisionGroup (E := F) (A := A)

/-- One set of rational primes controls the two spectra and the factorization
on restriction to the real subfield. -/
structure IsComparisonSet (D : CentralSimpleUnitaryData E F A (r + 1))
    (J : SpectralLevels F Gd) (q : Global.FinitePlace ℚ) (w w' : Global.FinitePlace F)
    (b : Finset (Global.FinitePlace E)) (t : Finset (Global.FinitePlace ℚ)) : Prop where
  bad : divisionBadPlaces D ⊆ Finset.univ.disjSum t
  compatible : HasCompatibleDivisionLevels D t J.allPlaces (divisionGoodLevels D)
  auxiliary : q ∈ t
  first : w ∈ numberFieldExceptionalPreimage t
  second : w' ∈ numberFieldExceptionalPreimage t
  realBase : b ⊆ numberFieldExceptionalPreimage t

variable {J : SpectralLevels F (divisionGroup (E := F) (A := A))} {q : Global.FinitePlace ℚ} {w w' : Global.FinitePlace F}
  {b : Finset (Global.FinitePlace E)} {t : Finset (Global.FinitePlace ℚ)}

omit [FiniteDimensional E A] [Algebra.IsCentral F A] in
theorem IsComparisonSet.good (h : IsComparisonSet D J q w w' b t) (v : AwayPlaces ℚ t) :
    IsDivisionGoodPlace D v.1 := by
  by_contra hn
  refine v.2 (Finset.inr_mem_disjSum.mp (h.bad ?_))
  rw [divisionBadPlaces, Set.Finite.mem_toFinset]
  exact Or.inr ⟨v.1, hn, rfl⟩

omit [IsTotallyComplex F] in
theorem comparison_preimage_iff (E : Type) [Field E] [NumberField E] [Algebra E F]
    (t : Finset (Global.FinitePlace ℚ)) (p : Global.FinitePlace F) :
    p ∈ numberFieldExceptionalPreimage t ↔ p.under (𝓞 E) ∈ numberFieldExceptionalPreimage t := by
  let u : FinitePlacesAbove F (p.under (𝓞 ℚ)) := ⟨p, liesOver_under p⟩
  have he : (p.under (𝓞 E)).under (𝓞 ℚ) = p.under (𝓞 ℚ) :=
    finitePlacesAbove_under _ ((finitePlacesAboveTower (E := E) _).symm u).1
  simp only [mem_numberFieldExceptionalPreimage, he]

theorem exists_comparisonSet (D : CentralSimpleUnitaryData E F A (r + 1))
    (J : SpectralLevels F Gd) (q : Global.FinitePlace ℚ) (w w' : Global.FinitePlace F)
    (b : Finset (Global.FinitePlace E)) : ∃ t, IsComparisonSet D J q w w' b t := by
  obtain ⟨t₀, ht₀⟩ := exists_compatibleDivisionLevels D J.allPlaces J.integral J.eventual
  let t := t₀ ∪ (divisionBadPlaces D).toRight ∪ b.image (fun v => v.under (𝓞 ℚ)) ∪
    {q, w.under (𝓞 ℚ), w'.under (𝓞 ℚ)}
  refine ⟨t, ?_, ht₀ t ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | p) hp
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · exact Finset.inr_mem_disjSum.mpr (by simp [t, hp])
  · intro p hp
    simp [t, hp]
  · simp [t]
  · simp [t]
  · simp [t]
  · intro v hv
    apply (mem_numberFieldExceptionalPreimage t v).mpr
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))

end Langlands.Shimura.HarrisClozel
