import Langlands.BaseChange.Unitary.SimilitudeLeviProductCharacters
import Langlands.BaseChange.Unitary.SimilitudeLeviProductExpansion
import Langlands.BaseChange.Unitary.SimilitudeLeviSatakeLinearity

/-! # Satake transforms of spherical expansions on product Levis -/

noncomputable section

set_option autoImplicit false

open Topology Langlands.HarmonicAnalysis Langlands.Shimura Langlands.GeneralLinear
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

section Combination

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  {I : Type*} [Fintype I] (K : CompactOpenLevel H) (c : I → ℂ) (g : I → H)

/-- The finite combination of spherical indicators at the representatives `g`. -/
def levelCombination : SchwartzBruhat H := ∑ i, c i • levelDoubleCoset K (g i)

theorem levelCombination_mem : levelCombination K c g ∈
    Hecke.TestFunction.biInvariant K.subgroup K.subgroup :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (levelDoubleCoset_mem K (g i)))

end Combination

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
  (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) {I : Type*} [Fintype I]

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

theorem satakeTransform_levelCombination (χ : C.UnramifiedCharacter) (c : I → ℂ) (g : I → C.G) :
    C.satakeTransform (levelCombination C.K c g) χ.val =
      ∑ i, c i * C.satakeTransform (levelDoubleCoset C.K (g i)) χ.val :=
  C.satakeTransform_sum χ c _ (fun i => levelDoubleCoset_mem C.K (g i))

variable (α : ∀ j : LeadingBlock B, C.diagonalBlock (B.size j.val) →* ℂˣ)
  (χ : C.UnramifiedCharacter) (c : I → ℂ) (g : I → C.standardLevi P)

set_option maxHeartbeats 1400000 in
include hO in
/-- The middle group contributes its own spherical transform in each summand. -/
theorem leviSatakeTransform_sum_middle (i : MiddleBlock B) [NeZero (B.size i.val)]
    (β : (C.antidiagonalRank (B.size i.val)).T →* ℂˣ)
    (hχ : χ.val = (productTorusCharacter α β).comp (C.leviTorusEquivMiddle B P hP hB i).toMonoidHom) :
    let A := C.antidiagonalRank (B.size i.val)
    let e := C.leviProductEquivMiddle B P hP hB i
    C.leviSatakeTransform P (levelCombination (C.leviLevel P) c g) χ.val =
      ∑ l, (c l * A.satakeTransform (levelDoubleCoset A.K (e (g l)).2) β) *
        ∏ j, C.linearBlockSatakeTransform
          (levelDoubleCoset (C.linearBlockLevel (B.size j.val)) ((e (g l)).1 j)) (α j) := by
  intro A e
  let eT := C.leviTorusEquivMiddle B P hP hB i
  have hcomp : χ.val.comp eT.symm.toMonoidHom = productTorusCharacter α β := by
    rw [hχ]
    apply MonoidHom.ext
    intro t
    exact congrArg (productTorusCharacter α β) (eT.apply_symm_apply t)
  unfold levelCombination
  rw [C.leviSatakeTransform_sum P χ c _ (fun l => levelDoubleCoset_mem _ (g l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he := C.leviSatakeTransform_eq_productMiddle B P hP hB O hO i
    (levelDoubleCoset (C.leviLevel P) (g l))
    (fun j => levelDoubleCoset (C.linearBlockLevel (B.size j.val)) ((e (g l)).1 j))
    (levelDoubleCoset A.K (e (g l)).2) (C.levelDoubleCoset_productMiddle B P hP hB O hO i (g l)) χ.val
  dsimp only at he
  rw [hcomp] at he
  simp only [productLeadingCharacter_productTorusCharacter, productLastCharacter_productTorusCharacter] at he
  rw [he, mul_assoc, mul_comm _ (A.satakeTransform _ β)]

variable [SecondCountableTopology S] (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S))

set_option maxHeartbeats 1400000 in
include hO in
/-- The multiplier torus contributes the last scalar integral in each summand. -/
theorem leviSatakeTransform_sum_multiplier (h : IsEmpty (MiddleBlock B))
    (β : (⊤ : Subgroup Sˣ) →* ℂˣ)
    (hχ : χ.val = (productTorusCharacter α β).comp (C.leviTorusEquivMultiplier B P hP hB h).toMonoidHom) :
    let A := multiplierLevel O ho hc
    let e := C.leviProductEquivMultiplier B P hP hB h
    C.leviSatakeTransform P (levelCombination (C.leviLevel P) c g) χ.val =
      ∑ l, (c l * multiplierSatakeTransform O ho hc (levelDoubleCoset A (e (g l)).2) β) *
        ∏ j, C.linearBlockSatakeTransform
          (levelDoubleCoset (C.linearBlockLevel (B.size j.val)) ((e (g l)).1 j)) (α j) := by
  intro A e
  let eT := C.leviTorusEquivMultiplier B P hP hB h
  have hcomp : χ.val.comp eT.symm.toMonoidHom = productTorusCharacter α β := by
    rw [hχ]
    apply MonoidHom.ext
    intro t
    exact congrArg (productTorusCharacter α β) (eT.apply_symm_apply t)
  unfold levelCombination
  rw [C.leviSatakeTransform_sum P χ c _ (fun l => levelDoubleCoset_mem _ (g l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he := C.leviSatakeTransform_eq_productMultiplier B P hP hB O hO ho hc h
    (levelDoubleCoset (C.leviLevel P) (g l))
    (fun j => levelDoubleCoset (C.linearBlockLevel (B.size j.val)) ((e (g l)).1 j))
    (levelDoubleCoset A (e (g l)).2) (C.levelDoubleCoset_productMultiplier B P hP hB O hO ho hc h (g l)) χ.val
  dsimp only at he
  rw [hcomp] at he
  simp only [productLeadingCharacter_productTorusCharacter, productLastCharacter_productTorusCharacter] at he
  rw [he, mul_assoc, mul_comm _ (multiplierSatakeTransform O ho hc _ β)]

end SimilitudeModel

end Langlands.BaseChange.Unitary
