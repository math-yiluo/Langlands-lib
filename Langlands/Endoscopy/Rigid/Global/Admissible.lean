import Langlands.Endoscopy.Rigid.Global.Band
import Langlands.Galois.RestrictedRamification.Unramified
import Langlands.GaloisCohomology.Field.OpenSubgroup
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Arithmetic conditions on the levels of the global rigid band

Kaletha, *Global rigid inner forms*, Conditions 3.3.1. The places over `v`
are indexed by the cosets of the decomposition group of its chosen lift.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GaloisCohomology IsDedekindDomain IntermediateField
open scoped nonZeroDivisors

universe u

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- Finite places in a set that can also contain infinite places. -/
def finitePart (S : Finset (Place F)) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | Sum.inr v ∈ S}

/-- Fullness at finite places. Infinite places will all be required separately. -/
def FullFinitePart (S : Finset (Place F)) : Prop :=
  ∀ v ∈ finitePart S, ∀ w : HeightOneSpectrum (𝓞 F), v.asIdeal.under ℤ = w.asIdeal.under ℤ →
    w ∈ finitePart S

/-- Each ideal class admits a nonzero integral representative supported over `S`. -/
def ClassRepresentatives (E : Type u) [Field E] [NumberField E] [Algebra F E]
    (S : Finset (Place F)) : Prop :=
  ∀ c : ClassGroup (𝓞 E), ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = c ∧
    ∀ w : HeightOneSpectrum (𝓞 E), (I : Ideal (𝓞 E)) ≤ w.asIdeal →
      w ∈ finitePlacesAbove E (finitePart S)

namespace Index

variable (i : Index F)

/-- The finite Galois extension at this level. -/
abbrev field : IntermediateField F (AlgebraicClosure F) :=
  fixedField (i.level.subgroup : Subgroup Gal(AlgebraicClosure F/F))

instance numberField : NumberField i.field := NumberField.of_module_finite F i.field

/-- Places of the finite extension above `v` in decomposition group coordinates. -/
abbrev Above (v : Place F) := i.level.Quot ⧸ (i.incl ι v).range

/-- The chosen lift is the identity coset. -/
def liftPlace (v : Place F) : i.Above ι v := QuotientGroup.mk (1 : i.level.Quot)

theorem stabilizer_liftPlace (v : Place F) :
    MulAction.stabilizer i.level.Quot (i.liftPlace ι v) = (i.incl ι v).range :=
  MulAction.stabilizer_quotient _

/-- Condition 3.3.1(3) requires the actual stabilizer, including its position
inside the Galois group. -/
def RealizesStabilizers : Prop :=
  ∀ (v : Place F) (w : i.Above ι v), ∃ v' ∈ i.places, ∃ w' : i.Above ι v',
    MulAction.stabilizer i.level.Quot w = MulAction.stabilizer i.level.Quot w'

/-- Condition 3.3.1(4) concerns the chosen lifts themselves. -/
def CoversElements : Prop :=
  ∀ σ : i.level.Quot, ∃ v ∈ i.places, σ ∈ (i.incl ι v).range

theorem coversElements_iff : i.CoversElements ι ↔
    ∀ σ : i.level.Quot, ∃ v ∈ i.places, σ • i.liftPlace ι v = i.liftPlace ι v := by
  simp only [CoversElements, ← stabilizer_liftPlace, MulAction.mem_stabilizer_iff]

/-- Full set, exponent in `ℕ_S`, and the four conditions of §3.3. -/
def Admissible : Prop :=
  FullFinitePart i.places ∧
  (∀ v : HeightOneSpectrum (𝓞 F), ((i.level.order : ℕ) : 𝓞 F) ∈ v.asIdeal →
    v ∈ finitePart i.places) ∧
  (∀ v : InfinitePlace F, Sum.inl v ∈ i.places) ∧
  IsUnramifiedOutside (finitePart i.places) i.field ∧
  ClassRepresentatives i.field i.places ∧ i.RealizesStabilizers ι ∧ i.CoversElements ι

/-- Enlarge the set of places while keeping the field, exponent and lifts. -/
def withPlaces (S : Finset (Place F)) : Index F := ⟨i.level, S⟩

variable {ι i}

theorem Admissible.enlarge (h : i.Admissible ι) {S : Finset (Place F)} (hs : i.places ⊆ S)
    (hf : FullFinitePart S) : (i.withPlaces S).Admissible ι := by
  obtain ⟨_, hn, ha, hu, hc, hd, hg⟩ := h
  have hsub : finitePart i.places ⊆ finitePart S := fun _ hv => hs hv
  refine ⟨hf, fun v hv => hsub (hn v hv), fun v => hs (ha v), hu.mono hsub, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨I, hI, hw⟩ := hc c
    exact ⟨I, hI, fun w hw' => finitePlacesAbove_mono hsub (hw w hw')⟩
  · intro v w
    obtain ⟨v', hv', hw⟩ := hd v w
    exact ⟨v', hs hv', hw⟩
  · intro σ
    obtain ⟨v, hv, hσ⟩ := hg σ
    exact ⟨v, hs hv, hσ⟩

end Index

/-- An exhaustive tower as in (3.8)–(3.9) with an admissible diagonal
sequence of exponents. Restrictions of the fixed embeddings give the lifts. -/
def Tower.Admissible (T : Tower F) : Prop := ∀ n, (T.stage n).Admissible ι

end Langlands.Endoscopy.Rigid.Global
