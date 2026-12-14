import Langlands.Shimura.Unitary.HarrisClozelPrimeCoordinates

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.Unramified.WeakInduction
open scoped NumberField Classical

namespace Langlands.Shimura.HarrisClozel

variable (F : Type) [Field F] [NumberField F] (t : Finset (Global.FinitePlace ℚ))

/-- The places outside a finite exceptional set. -/
abbrev AwayPlaces (K : Type) [Field K] [NumberField K] (s : Finset (Global.FinitePlace K)) :=
  {w : Global.FinitePlace K // w ∉ s}

local notation "Q" => AwayPlaces ℚ t
local notation "S" => numberFieldExceptionalPreimage (L := F) t
local notation "W" => AwayPlaces F S
local notation "B" => (Σ q : Q, FinitePlacesAbove F q.1)

/-- Flatten the blocks of places over the rational primes outside the exceptional set. -/
def primeBlockEquiv : B ≃ W where
  toFun x := ⟨x.2.1, by rw [mem_numberFieldExceptionalPreimage, finitePlacesAbove_under _ x.2]; exact x.1.2⟩
  invFun w := ⟨⟨w.1.under (𝓞 ℚ), fun h => w.2 ((mem_numberFieldExceptionalPreimage t _).mpr h)⟩,
    ⟨w.1, liesOver_under w.1⟩⟩
  left_inv x := Sigma.subtype_ext (Subtype.ext (finitePlacesAbove_under x.1.1 x.2)) rfl
  right_inv _ := rfl

/-- Assemble a family of local objects given separately over each rational prime. -/
def assemblePrimeBlocks {Y : W → Type*}
    (f : ∀ q : Q, ∀ w : FinitePlacesAbove F q.1, Y (primeBlockEquiv F t ⟨q, w⟩)) : ∀ w, Y w :=
  Equiv.piCongrLeft Y (primeBlockEquiv F t) (fun x => f x.1 x.2)

theorem assemblePrimeBlocks_apply {Y : W → Type*}
    (f : ∀ q : Q, ∀ w : FinitePlacesAbove F q.1, Y (primeBlockEquiv F t ⟨q, w⟩))
    (q : Q) (w : FinitePlacesAbove F q.1) :
    assemblePrimeBlocks F t f (primeBlockEquiv F t ⟨q, w⟩) = f q w :=
  Equiv.piCongrLeft_apply_apply Y (primeBlockEquiv F t) (fun x => f x.1 x.2) ⟨q, w⟩

/-- The support upstairs of a finite collection of rational prime blocks. -/
def primeBlockSupport (T : Finset Q) : Finset W :=
  (T.sigma (fun q => (Finset.univ : Finset (FinitePlacesAbove F q.1)))).map
    (primeBlockEquiv F t).toEmbedding

theorem prod_primeBlockSupport (T : Finset Q) (f : W → ℂ) :
    (∏ w ∈ primeBlockSupport F t T, f w) =
      ∏ q ∈ T, ∏ w : FinitePlacesAbove F q.1, f (primeBlockEquiv F t ⟨q, w⟩) := by
  rw [primeBlockSupport, Finset.prod_map, Finset.prod_sigma]
  rfl

theorem primeBlockSupport_union (T : Finset Q) :
    S ∪ (primeBlockSupport F t T).map (Function.Embedding.subtype _) =
      numberFieldExceptionalPreimage (L := F) (t ∪ T.map (Function.Embedding.subtype _)) := by
  ext w
  rw [Finset.mem_union, mem_numberFieldExceptionalPreimage, mem_numberFieldExceptionalPreimage,
    Finset.mem_union]
  apply or_congr_right
  rw [Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨⟨q, v⟩, hv, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨q, (Finset.mem_sigma.mp hv).1, (finitePlacesAbove_under q.1 v).symm⟩
  · rintro ⟨q, hq, he⟩
    have hw : w.under (𝓞 ℚ) ∉ t := by rw [← he]; exact q.2
    let x : W := ⟨w, by rwa [mem_numberFieldExceptionalPreimage]⟩
    refine ⟨x, ?_, rfl⟩
    refine Finset.mem_map.mpr ⟨(primeBlockEquiv F t).symm x, ?_, (primeBlockEquiv F t).apply_symm_apply x⟩
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩
    exact (show q = ((primeBlockEquiv F t).symm x).1 from Subtype.ext he) ▸ hq

variable (E : Type) [Field E] [NumberField E] [Algebra E F]

theorem divisionTestPlaces_eq_preimage :
    divisionTestPlaces E F t = Finset.univ.disjSum S := by
  ext v
  cases v with
  | inl v => simp
  | inr w =>
    let u : FinitePlacesAbove F (w.under (𝓞 ℚ)) := ⟨w, liesOver_under w⟩
    have he : (w.under (𝓞 E)).under (𝓞 ℚ) = w.under (𝓞 ℚ) :=
      finitePlacesAbove_under _ ((finitePlacesAboveTower (E := E) _).symm u).1
    simp [he]

theorem divisionTestPlaces_primeBlockSupport (T : Finset Q) :
    divisionTestPlaces E F (t ∪ T.map (Function.Embedding.subtype _)) =
      Finset.univ.disjSum (S ∪ (primeBlockSupport F t T).map (Function.Embedding.subtype _)) := by
  rw [divisionTestPlaces_eq_preimage, primeBlockSupport_union]

end Langlands.Shimura.HarrisClozel
