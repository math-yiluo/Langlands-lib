import Langlands.Global.ArthurTruncationCancellationProof
import Langlands.LinearAlgebra.ArthurCombinatoricsGamma
import Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime

/-! # Arthur's `Γ'` expansion of the relative truncation operator

In relative form, Arthur's formula (2.1) (*The trace formula in invariant form*, 1981, §2, p. 13)
for standard parabolic subgroups `R ⊆ P` and `H, X ∈ 𝔞_0` is

`Γ'^P_R(H, X) = ∑_{R ⊆ S ⊆ P} (−1)^{dim 𝔞_S^P} τ_R^S(H) τ̂_S^P(H − X)`,

The unnumbered shifted-cutoff identity on the same page gives, with the relative sign,

`(−1)^{dim 𝔞_Q^P} τ̂_Q^P(H − X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_Q^R} τ̂_Q^R(H) Γ'^P_R(H, X)`.

Substituting this into the definition of `Λ^{T + X, P}` and regrouping the cosets gives, for a
function `φ` on `G(𝔸)` that is left invariant under `P(F)`,

`Λ^{T + X, P} φ(x) = ∑_{R ⊆ P} ∑_{δ ∈ R(F)\P(F)} Λ^{T, R} φ(δx) Γ'^P_R(H_0(δx) − T, X)`,

each inner sum having only finitely many nonzero terms. This adapts the substitution in Arthur's
trace kernel (1981, pp. 16–17) to relative truncations. The resulting cutoff expansion is an
input to the proof of the pairing stated in Lapid 2011, formula (11), p. 321.

The function `ArthurRelative.gammaPrime` (`Γ'^P_R(H, X)`) is defined in
`Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime`.

* `ArthurRelative.tauHat_sub_eq_sum_gammaPrime`: the inversion formula.
* `ArthurRelative.gammaPrime_eq_rootPairing`: `Γ'` is the root-system function
  `ArthurCombinatorics.gammaPrime` on `𝔞_0^G`.
* `ArthurRelative.gammaPrime_eq_prod`: the product formula
  `Γ'^P_R(H, X) = ∏_{α ∈ Δ_0^P ∖ Δ_0^R} ([α(H_R) > 0] − [ϖ_α^P(H − X) > 0])`.
* `ArthurRelative.exists_abs_eval_le_of_gammaPrime_ne_zero`: Arthur's support bound (Arthur 1981,
  Lemma 2.1) in linear form.
* `ArthurTruncation.gammaPrime_rationalParabolic_mul`: `Γ'^P_R(H_0(δx) − T, X)` is left invariant
  under `R(F)`.
* `ArthurTruncation.gammaPrime_support_finite`: for fixed `x`, only finitely many
  `δ ∈ R(F)\P(F)` have `Γ'^P_R(H_0(δx) − T, X) ≠ 0`.
* `ArthurTruncation.relativeTruncation_add_eq_sum_gammaPrime`: the expansion of `Λ^{T + X, P}`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

include hν in
/-- **The inversion of `Γ'`** (Arthur 1981, §2, p.13): for `Q ⊆ P`,
`(−1)^{dim 𝔞_Q^P} τ̂_Q^P(H − X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_Q^R} τ̂_Q^R(H) Γ'^P_R(H, X)`. -/
theorem tauHat_sub_eq_sum_gammaPrime {SQ SP : Finset (characterLattice T)} (hQP : SQ ⊆ SP)
    (hSP : (SP : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) (H X : V T) :
    (-1 : ℂ) ^ (SP.card - SQ.card) *
        (tauHat hG hi ν D (SQ : Set (characterLattice T)) (SP : Set (characterLattice T))
          (H - X) : ℂ) =
      ∑ SR ∈ SP.powerset.filter (SQ ⊆ ·),
        (-1 : ℂ) ^ (SR.card - SQ.card) *
          (tauHat hG hi ν D (SQ : Set (characterLattice T)) (SR : Set (characterLattice T)) H : ℂ) *
          (gammaPrime hG hi ν D SR SP H X : ℂ) := by
  simp only [gammaPrime, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_sum]
  rw [sum_comm' (t' := SP.powerset.filter (SQ ⊆ ·)) (s' := fun SS => SS.powerset.filter (SQ ⊆ ·))]
  · have key : ∀ SS ∈ SP.powerset.filter (SQ ⊆ ·),
        ∑ SR ∈ SS.powerset.filter (SQ ⊆ ·),
          (-1 : ℂ) ^ (SR.card - SQ.card) *
            (tauHat hG hi ν D (SQ : Set (characterLattice T)) (SR : Set (characterLattice T))
              H : ℂ) *
            ((-1 : ℂ) ^ (SP.card - SS.card) *
              (tau hG hi ν D (SR : Set (characterLattice T)) (SS : Set (characterLattice T))
                H : ℂ) *
              (tauHat hG hi ν D (SS : Set (characterLattice T)) (SP : Set (characterLattice T))
                (H - X) : ℂ)) =
        if SQ = SS then
          (-1 : ℂ) ^ (SP.card - SS.card) *
            (tauHat hG hi ν D (SS : Set (characterLattice T)) (SP : Set (characterLattice T))
              (H - X) : ℂ)
        else 0 := by
      intro SS hS
      obtain ⟨hSP', hQS⟩ := mem_filter.mp hS
      have hSP' := mem_powerset.mp hSP'
      have hsum := sum_tauHat_mul_tau hG hi hν D hQS
        (fun _ h => hSP (hSP' h)) H
      calc
        _ = ((-1 : ℂ) ^ (SP.card - SS.card) *
              (tauHat hG hi ν D (SS : Set (characterLattice T)) (SP : Set (characterLattice T))
                (H - X) : ℂ)) *
            ∑ SR ∈ SS.powerset.filter (SQ ⊆ ·),
              (-1 : ℂ) ^ (SR.card - SQ.card) *
                (tauHat hG hi ν D (SQ : Set (characterLattice T)) (SR : Set (characterLattice T))
                  H : ℂ) *
                (tau hG hi ν D (SR : Set (characterLattice T)) (SS : Set (characterLattice T))
                  H : ℂ) := by
          rw [mul_sum]
          refine sum_congr rfl fun SR _ => ?_
          ring
        _ = _ := by
          rw [hsum]
          split_ifs <;> simp
    rw [sum_congr rfl key, sum_ite_eq]
    rw [ite_eq_left (mem_filter.mpr ⟨mem_powerset.mpr hQP, le_rfl⟩)]
  · intro SR SS
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hRP, hQR⟩, hSP', hRS⟩
      exact ⟨⟨hRS, hQR⟩, hSP', hQR.trans hRS⟩
    · rintro ⟨⟨hRS, hQR⟩, hSP', hQS⟩
      exact ⟨⟨hRS.trans hSP', hQR⟩, hSP', hRS⟩

include hG hi in
private theorem map_standardIndex' (S : Finset (characterLattice T))
    (hS : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) :
    (standardIndex hG hi ν (S : Set (characterLattice T))).map
      (Function.Embedding.subtype (· ∈ RelativeRoot.indivisibleRoots i)) = S := by
  ext α
  rw [mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ((mem_standardIndex hG hi ν).mp hβ).2
  · intro hα
    refine ⟨⟨α, simpleRelativeRoots_subset_indivisibleRoots hG hi ν (hS hα)⟩, ?_, rfl⟩
    exact (mem_standardIndex hG hi ν).mpr ⟨hS hα, hα⟩

/-- The group's `Γ'` is the root-system function `ArthurCombinatorics.gammaPrime` of Arthur's root
system `rootPairing hG hi D`, at the index sets of `R ⊆ P` and the `𝔞_0^G`-components of `H`
and `X`. -/
theorem gammaPrime_eq_rootPairing {SR SP : Finset (characterLattice T)} (hRP : SR ⊆ SP)
    (hSP : (SP : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) (H X : V T) :
    gammaPrime hG hi ν D SR SP H X =
      ArthurCombinatorics.gammaPrime (rootPairing hG hi D)
        (standardIndex hG hi ν (SR : Set (characterLattice T)))
        (standardIndex hG hi ν (SP : Set (characterLattice T)))
        (toCorootSpan hG hi D H) (toCorootSpan hG hi D X) := by
  let idx (S : Finset (characterLattice T)) := standardIndex hG hi ν (S : Set (characterLattice T))
  let valEmb := Function.Embedding.subtype (· ∈ RelativeRoot.indivisibleRoots i)
  have hmap {S : Finset (characterLattice T)} (hS : S ⊆ SP) : (idx S).map valEmb = S :=
    map_standardIndex' hG hi S (fun _ ha => hSP (hS ha))
  have hidx {A B : Finset (characterLattice T)} (hAB : A ⊆ B) : idx A ⊆ idx B :=
    standardIndex_mono hG hi ν (fun _ h => hAB h)
  have hcard {S : Finset (characterLattice T)} (hS : S ⊆ SP) : (idx S).card = S.card := by
    rw [← card_map (f := valEmb), hmap hS]
  unfold gammaPrime ArthurCombinatorics.gammaPrime
  apply sum_bij (fun SS _ => idx SS)
  · intro SS hSS
    rcases mem_filter.mp hSS with ⟨hSS, hRS⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (hidx (mem_powerset.mp hSS)), hidx hRS⟩
  · intro S₁ h₁ S₂ h₂ he
    have hm := congrArg (fun s => s.map valEmb) he
    rwa [hmap (mem_powerset.mp (mem_filter.mp h₁).1),
      hmap (mem_powerset.mp (mem_filter.mp h₂).1)] at hm
  · intro Θ hΘ
    obtain ⟨hΘP, hRΘ⟩ := mem_filter.mp hΘ
    have hΘP := mem_powerset.mp hΘP
    let SS := Θ.map valEmb
    have hSSP : SS ⊆ SP := by
      rw [← hmap le_rfl]
      exact map_subset_map.mpr hΘP
    have hRSS : SR ⊆ SS := by
      rw [← hmap hRP]
      exact map_subset_map.mpr hRΘ
    exact ⟨SS, mem_filter.mpr ⟨mem_powerset.mpr hSSP, hRSS⟩,
      map_injective (f := valEmb) (hmap hSSP)⟩
  · intro SS hSS
    obtain ⟨hSSP, hRS⟩ := mem_filter.mp hSS
    have hSSP := mem_powerset.mp hSSP
    rw [card_sdiff_of_subset (hidx hSSP), hcard le_rfl, hcard hSSP]
    unfold tau tauHat
    rw [map_sub]

/-- **The product formula for `Γ'`** (in the group's notation): for `R ⊆ P`,
`Γ'^P_R(H, X) = ∏_{α ∈ Δ_0^P ∖ Δ_0^R} ([α(H_R) > 0] − [ϖ_α^P(H − X) > 0])`, where
`H_R = levelProjection SR H` and `ϖ_α^P = weight SP α`. -/
theorem gammaPrime_eq_prod {SR SP : Finset (characterLattice T)} (hRP : SR ⊆ SP)
    (hSP : (SP : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) (H X : V T) :
    gammaPrime hG hi ν D SR SP H X =
      ∏ α ∈ SP \ SR,
        ((if 0 < eval T α (levelProjection hG hi ν D (SR : Set (characterLattice T)) H)
            then 1 else 0) -
          (if 0 < weight hG hi ν D (SP : Set (characterLattice T)) α (H - X) then 1 else 0)) := by
  let idx (S : Finset (characterLattice T)) := standardIndex hG hi ν (S : Set (characterLattice T))
  let valEmb := Function.Embedding.subtype (· ∈ RelativeRoot.indivisibleRoots i)
  have hmap {S : Finset (characterLattice T)} (hS : S ⊆ SP) : (idx S).map valEmb = S :=
    map_standardIndex' hG hi S (fun _ ha => hSP (hS ha))
  have hidx : idx SR ⊆ idx SP := standardIndex_mono hG hi ν (fun _ h => hRP h)
  have hdiff : (idx SP \ idx SR).map valEmb = SP \ SR := by
    rw [Finset.map_sdiff, hmap le_rfl, hmap hRP]
  rw [gammaPrime_eq_rootPairing hG hi D hRP hSP,
    ArthurCombinatorics.gammaPrime_eq_prod _ hidx, ← hdiff, prod_map]
  refine prod_congr rfl fun β _ => ?_
  have h1 : eval T (valEmb β) (levelProjection hG hi ν D (SR : Set (characterLattice T)) H) =
      (rootPairing hG hi D).root' β
        (ArthurCombinatorics.levelProjection (rootPairing hG hi D) (idx SR)
          (toCorootSpan hG hi D H)) :=
    eval_levelProjection hG hi ν D _ β H
  have h2 : weight hG hi ν D (SP : Set (characterLattice T)) (valEmb β) (H - X) =
      ArthurCombinatorics.weightCoordinate (rootPairing hG hi D) (idx SP) β
        (toCorootSpan hG hi D H - toCorootSpan hG hi D X) := by
    rw [← map_sub]
    exact LinearMap.congr_fun (weight_of_mem hG hi ν D _ β.2) (H - X)
  rw [h1, h2]

include hν in
/-- **Arthur's support bound for `Γ'`** (Arthur 1981, Lemma 2.1, in linear form; in the group's
notation): for `R ⊆ P` there is `C ≥ 0` such that `Γ'^P_R(H, X) ≠ 0` implies
`|α(H_R)| ≤ C ∑_{β ∈ Δ_0^P ∖ Δ_0^R} |ϖ_β^P(X)|` for every `α ∈ Δ_0^P ∖ Δ_0^R`. -/
theorem exists_abs_eval_le_of_gammaPrime_ne_zero {SR SP : Finset (characterLattice T)}
    (hRP : SR ⊆ SP) (hSP : (SP : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H X : V T, gammaPrime hG hi ν D SR SP H X ≠ 0 →
      ∀ α ∈ SP \ SR,
        |eval T α (levelProjection hG hi ν D (SR : Set (characterLattice T)) H)| ≤
          C * ∑ β ∈ SP \ SR, |weight hG hi ν D (SP : Set (characterLattice T)) β X| := by
  have := finite_indivisibleRoots hG hi
  have := Fintype.ofFinite (RelativeRoot.indivisibleRoots i)
  let idx (S : Finset (characterLattice T)) := standardIndex hG hi ν (S : Set (characterLattice T))
  let valEmb := Function.Embedding.subtype (· ∈ RelativeRoot.indivisibleRoots i)
  have hmap {S : Finset (characterLattice T)} (hS : S ⊆ SP) : (idx S).map valEmb = S :=
    map_standardIndex' hG hi S (fun _ ha => hSP (hS ha))
  have hidx : idx SR ⊆ idx SP := standardIndex_mono hG hi ν (fun _ h => hRP h)
  have hdiff : (idx SP \ idx SR).map valEmb = SP \ SR := by
    rw [Finset.map_sdiff, hmap le_rfl, hmap hRP]
  obtain ⟨C, hC, hbound⟩ := ArthurCombinatorics.exists_abs_root'_le_of_gammaPrime_ne_zero
    (base hG hi hν D) hidx (standardIndex_subset_support hG hi D hν _)
  refine ⟨C, hC, fun H X hne α hα => ?_⟩
  rw [← hdiff, mem_map] at hα
  obtain ⟨β, hβ, rfl⟩ := hα
  have h := hbound _ _ ((gammaPrime_eq_rootPairing hG hi D hRP hSP H X) ▸ hne) β hβ
  have hsum : ∑ j ∈ idx SP \ idx SR,
      |ArthurCombinatorics.weightCoordinate (rootPairing hG hi D) (idx SP) j
        (toCorootSpan hG hi D X)| =
      ∑ e ∈ SP \ SR, |weight hG hi ν D (SP : Set (characterLattice T)) e X| := by
    rw [← hdiff, sum_map]
    refine sum_congr rfl fun e _ => ?_
    exact congrArg abs
      (LinearMap.congr_fun (weight_of_mem hG hi ν D (SP : Set (characterLattice T)) e.2) X).symm
  rw [← hsum]
  change |eval T (β : characterLattice T) _| ≤ _
  rw [eval_levelProjection]
  exact h

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open AdelicGroupPoints ArthurParabolicSpaces

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (Tp : V T)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Rat" => rationalSubgroup F G
local notation "Pᵣ[" S "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν (S : Set Roots))
local notation "C[" Q "," P "]" => NestedCosets (Pᵣ[Q]) (Pᵣ[P])
local notation "H₀" => height hi hK hρ
local notation "CT[" S "]" => constantTerm F i ν (S : Set Roots)
local notation "τ[" Q "," P "]" => ArthurRelative.tau hG hi ν D (Q : Set Roots) (P : Set Roots)
local notation "τ̂[" Q "," P "]" => ArthurRelative.tauHat hG hi ν D (Q : Set Roots) (P : Set Roots)
local notation "Γ'[" R "," P "]" => ArthurRelative.gammaPrime hG hi ν D R P
local notation "Λ[" R "]" => relativeTruncation hG hi D hK hρ R Tp

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
include hG hi in
private theorem roots_subset' {S : Finset Roots} (hS : S ⊆ simpleFinset ν hG hi) :
    (S : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hS h)

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- `Γ'^P_R(H_0(δx) − T, X)` is left invariant under `R(F)`: for `a ∈ R(F)`,
`Γ'^P_R(H_0(ax) − T, X) = Γ'^P_R(H_0(x) − T, X)`. -/
theorem gammaPrime_rationalParabolic_mul {R P : Finset Roots}
    (hP : (P : Set Roots) ⊆ Δ) (X : V T) (a : Rat) (ha : a ∈ Pᵣ[R]) (x : Points) :
    Γ'[R,P] (H₀ ((a : Points) * x) - Tp) X = Γ'[R,P] (H₀ x - Tp) X := by
  unfold ArthurRelative.gammaPrime
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hSP, hRS⟩ := mem_filter.mp hS
  have hSP := mem_powerset.mp hSP
  have hRS' : (R : Set Roots) ⊆ S := fun _ h => hRS h
  have hSP' : (S : Set Roots) ⊆ P := fun _ h => hSP h
  have hSΔ : (S : Set Roots) ⊆ Δ := hSP'.trans hP
  have haS : a ∈ Pᵣ[S] := parabolicRationalSubgroup_mono hG hi hν hRS' hSΔ ha
  rw [tau_rationalParabolic_mul hG hi hν D hK hρ (hRS'.trans hSΔ) hSΔ Tp a ha x, sub_sub, sub_sub,
    tauHat_rationalParabolic_mul hG hi hν D hK hρ hSP' hP (Tp + X) a haS x]

include hν in
/-- **Finiteness for `Γ'`.** For `R ⊆ P`, `T, X ∈ 𝔞_0` and `x ∈ G(𝔸)`, only finitely many
`δ ∈ R(F)\P(F)` have `Γ'^P_R(H_0(δx) − T, X) ≠ 0`. Each term `τ_R^S(H) τ̂_S^P(H − X)` of `Γ'`
is finitely supported on `R(F)\P(F)`, by the finiteness of `τ̂_S^P` on `S(F)\P(F)` and of `τ_R^S`
on `R(F)\S(F)` (Arthur 1978, Lemma 5.1). -/
theorem gammaPrime_support_finite {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (X : V T) (x : Points) :
    (Function.support fun c : C[R,P] =>
      Γ'[R,P] (H₀ (((c.out : Rat) : Points) * x) - Tp) X).Finite := by
  have hPs : (P : Set Roots) ⊆ Δ := roots_subset' hG hi hP
  let w (S : Finset Roots) (c : C[R,P]) : ℤ :=
    (-1) ^ (P.card - S.card) * τ[R,S] (H₀ (((c.out : Rat) : Points) * x) - Tp) *
      τ̂[S,P] (H₀ (((c.out : Rat) : Points) * x) - Tp - X)
  have hterm (S : Finset Roots) (hS : S ∈ P.powerset.filter (R ⊆ ·)) :
      (Function.support (w S)).Finite := by
    obtain ⟨hSP, hRS⟩ := mem_filter.mp hS
    have hSP := mem_powerset.mp hSP
    have hRS' : (R : Set Roots) ⊆ S := fun _ h => hRS h
    have hSP' : (S : Set Roots) ⊆ P := fun _ h => hSP h
    have hSΔ : (S : Set Roots) ⊆ Δ := hSP'.trans hPs
    let f (a : Rat) : ℂ := (τ[R,S] (H₀ ((a : Points) * x) - Tp) : ℂ)
    let g (a : Rat) : ℂ := (τ̂[S,P] (H₀ ((a : Points) * x) - (Tp + X)) : ℂ)
    have hf : ∀ a ∈ Pᵣ[R], ∀ z, f (a * z) = f z := by
      intro a ha z
      simp only [f, Subgroup.coe_mul, mul_assoc,
        tau_rationalParabolic_mul hG hi hν D hK hρ (hRS'.trans hSΔ) hSΔ Tp a ha]
    have hg : ∀ a ∈ Pᵣ[S], ∀ z, g (a * z) = g z := by
      intro a ha z
      simp only [g, Subgroup.coe_mul, mul_assoc,
        tauHat_rationalParabolic_mul hG hi hν D hK hρ hSP' hPs (Tp + X) a ha]
    have hgfin : (Function.support fun c : C[S,P] => g (c.out : Rat)).Finite := by
      apply (relative_tauHat_finite hG hi hν D hK hρ hSP hP (Tp + X) x).subset
      intro c hc hzero
      apply hc
      beta_reduce at hzero
      change (τ̂[S,P] (H₀ (((c.out : Rat) : Points) * x) - (Tp + X)) : ℂ) = 0
      rw [hzero, Int.cast_zero]
    have hffin : ∀ c : C[S,P],
        (Function.support fun d : C[R,S] => f ((d.out : Rat) * (c.out : Rat))).Finite := by
      intro c
      apply (relative_tau_finite hG hi hν D hK hρ hRS (hSP.trans hP) Tp
        (((c.out : Rat) : Points) * x)).subset
      intro d hd hzero
      apply hd
      beta_reduce at hzero
      change (τ[R,S] (H₀ ((((d.out : Rat) * (c.out : Rat) : Rat) : Points) * x) - Tp) : ℂ) = 0
      rw [Subgroup.coe_mul, mul_assoc, hzero, Int.cast_zero]
    have hmono {Q R' : Finset Roots} (hQR : Q ⊆ R') (hR' : R' ⊆ P) : Pᵣ[Q] ≤ Pᵣ[R'] :=
      parabolicRationalSubgroup_mono hG hi hν (fun _ h => hQR h) (fun _ h => hPs (hR' h))
    have h := (tsum_nestedCosets (Pᵣ[R]) (Pᵣ[S]) (Pᵣ[P]) (hmono hRS hSP) (hmono hSP le_rfl)
      f g hf hg hgfin hffin).1
    apply h.subset
    intro c hc hzero
    apply hc
    have hz : (τ[R,S] (H₀ (((c.out : Rat) : Points) * x) - Tp) : ℂ) *
        (τ̂[S,P] (H₀ (((c.out : Rat) : Points) * x) - (Tp + X)) : ℂ) = 0 := hzero
    have hz' : τ[R,S] (H₀ (((c.out : Rat) : Points) * x) - Tp) *
        τ̂[S,P] (H₀ (((c.out : Rat) : Points) * x) - Tp - X) = 0 := by
      rw [sub_sub]
      exact_mod_cast hz
    simp only [w, mul_assoc, hz', mul_zero]
  apply (Set.Finite.biUnion (P.powerset.filter (R ⊆ ·)).finite_toSet
    (fun S hS => hterm S hS)).subset
  intro c hc
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact Set.mem_biUnion hS hne

omit [Mono i.hom.hom.left] in
include hG hi hν in
private theorem constantTerm_mul_parabolicRational' {J : Set Roots} (hJ : J ⊆ Δ)
    {φ : Points → ℂ} (hφ : ∀ a ∈ Pᵣ[J], ∀ x, φ ((a : Points) * x) = φ x)
    (a : Rat) (ha : a ∈ Pᵣ[J]) (x : Points) :
    CT[J] φ ((a : Points) * x) = CT[J] φ x := by
  let p := Standard.parabolicHom i ν J
  have hφ' (b : Points) (hb : b ∈ rationalImage F p) (z : Points) : φ (b * z) = φ z := by
    let c : Rat := ⟨b, rationalImage_le_rationalSubgroup p hb⟩
    exact hφ c ((mem_parabolicRationalSubgroup_iff c).mpr hb) z
  exact constantTerm_rationalParabolic_mul hG hi hν hJ hφ' a
    ((mem_parabolicRationalSubgroup_iff a).mp ha) x

private theorem tsum_sum_mul_right_of_finiteSupport' {I B : Type*} (s : Finset I)
    (a : I → B → ℂ) (b : B → ℂ) (hb : b.support.Finite) :
    (∑' j, (∑ i ∈ s, a i j) * b j) = ∑ i ∈ s, ∑' j, a i j * b j := by
  have hs (i : I) : Summable (fun j => a i j * b j) :=
    summable_of_hasFiniteSupport (hb.subset fun _ h => right_ne_zero_of_mul h)
  calc
    _ = ∑' j, ∑ i ∈ s, a i j * b j := tsum_congr fun j => sum_mul s (fun i => a i j) (b j)
    _ = _ := Summable.tsum_finsetSum (fun i _ => hs i)

set_option maxHeartbeats 1600000 in
include hν in
/-- **Arthur's `Γ'` expansion of the relative truncation.** This adapts the shifted-cutoff identity
and trace-kernel substitution of Arthur 1981, §2, p. 13 and pp. 16–17. For a standard `P` and a
function `φ` on `G(𝔸)` left invariant under `P(F)`, for all `T, X ∈ 𝔞_0` and
`x ∈ G(𝔸)`: for every `R ⊆ P` only finitely many `δ ∈ R(F)\P(F)` give a nonzero term, and
`Λ^{T + X, P} φ(x) = ∑_{R ⊆ P} ∑_{δ ∈ R(F)\P(F)} Λ^{T, R} φ(δx) Γ'^P_R(H_0(δx) − T, X)`. -/
theorem relativeTruncation_add_eq_sum_gammaPrime {P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) {φ : Points → ℂ}
    (hφ : ∀ a ∈ Pᵣ[P], ∀ x, φ ((a : Points) * x) = φ x) (X : V T) (x : Points) :
    (∀ R ∈ P.powerset, (Function.support fun c : C[R,P] =>
      Λ[R] φ (((c.out : Rat) : Points) * x) *
        (Γ'[R,P] (H₀ (((c.out : Rat) : Points) * x) - Tp) X : ℂ)).Finite) ∧
    relativeTruncation hG hi D hK hρ P (Tp + X) φ x =
      ∑ R ∈ P.powerset, ∑' c : C[R,P],
        Λ[R] φ (((c.out : Rat) : Points) * x) *
          (Γ'[R,P] (H₀ (((c.out : Rat) : Points) * x) - Tp) X : ℂ) := by
  let f (Q R : Finset Roots) (a : Rat) : ℂ :=
    CT[Q] φ ((a : Points) * x) * (τ̂[Q,R] (H₀ ((a : Points) * x) - Tp) : ℂ)
  let g (R : Finset Roots) (a : Rat) : ℂ := (Γ'[R,P] (H₀ ((a : Points) * x) - Tp) X : ℂ)
  have hPs : (P : Set Roots) ⊆ Δ := roots_subset' hG hi hP
  have hmono {Q R : Finset Roots} (hQR : Q ⊆ R) (hRP : R ⊆ P) : Pᵣ[Q] ≤ Pᵣ[R] :=
    parabolicRationalSubgroup_mono hG hi hν (fun _ h => hQR h) (fun _ h => hPs (hRP h))
  have hcut {R : Finset Roots} (hRP : R ⊆ P) :
      (Function.support fun c : C[R,P] => g R c.out).Finite := by
    apply (gammaPrime_support_finite hG hi hν D hK hρ Tp hP X x).subset
    intro c hc hzero
    apply hc
    beta_reduce at hzero
    change (Γ'[R,P] (H₀ (((c.out : Rat) : Points) * x) - Tp) X : ℂ) = 0
    rw [hzero, Int.cast_zero]
  refine ⟨fun R hR => (hcut (mem_powerset.mp hR)).subset fun c hc => right_ne_zero_of_mul hc, ?_⟩
  have hfinv {Q R : Finset Roots} (hQR : Q ⊆ R) (hRP : R ⊆ P) :
      ∀ a ∈ Pᵣ[Q], ∀ b : Rat, f Q R (a * b) = f Q R b := by
    intro a ha b
    have hQR' : (Q : Set Roots) ⊆ R := fun _ h => hQR h
    have hR : (R : Set Roots) ⊆ Δ := fun _ h => hPs (hRP h)
    have hφQ : ∀ a ∈ Pᵣ[Q], ∀ z, φ ((a : Points) * z) = φ z :=
      fun a ha => hφ a (hmono (hQR.trans hRP) le_rfl ha)
    simp only [f, Subgroup.coe_mul, mul_assoc,
      constantTerm_mul_parabolicRational' hG hi hν (hQR'.trans hR) hφQ a ha,
      tauHat_rationalParabolic_mul hG hi hν D hK hρ hQR' hR Tp a ha]
  have hregroup {Q R : Finset Roots} (hQR : Q ⊆ R) (hRP : R ⊆ P) :
      (Function.support fun c : C[Q,P] => f Q R c.out * g R c.out).Finite ∧
      (∑' c : C[R,P], (∑' d : C[Q,R], f Q R ((d.out : Rat) * (c.out : Rat))) * g R c.out) =
        ∑' c : C[Q,P], f Q R c.out * g R c.out := by
    have hg' : ∀ a ∈ Pᵣ[R], ∀ b : Rat, g R (a * b) = g R b := by
      intro a ha b
      simp only [g, Subgroup.coe_mul, mul_assoc,
        gammaPrime_rationalParabolic_mul hG hi hν D hK hρ Tp hPs X a ha]
    apply tsum_nestedCosets (Pᵣ[Q]) (Pᵣ[R]) (Pᵣ[P]) (hmono hQR hRP) (hmono hRP le_rfl)
      (f Q R) (g R) (hfinv hQR hRP) hg' (hcut hRP)
    intro c
    apply (relative_tauHat_finite hG hi hν D hK hρ hQR (hRP.trans hP) Tp
      (((c.out : Rat) : Points) * x)).subset
    intro d hd hzero
    apply hd
    simp only [f, Subgroup.coe_mul, mul_assoc, hzero, Int.cast_zero, mul_zero]
  let term (Q R : Finset Roots) : ℂ :=
    (-1 : ℂ) ^ (R.card - Q.card) * ∑' c : C[Q,P], f Q R c.out * g R c.out
  have hexpand (R : Finset Roots) (hR : R ∈ P.powerset) :
      (∑' c : C[R,P], Λ[R] φ (((c.out : Rat) : Points) * x) * g R c.out) =
        ∑ Q ∈ R.powerset, term Q R := by
    have hRP := mem_powerset.mp hR
    let a (Q : Finset Roots) (c : C[R,P]) :=
      (-1 : ℂ) ^ (R.card - Q.card) * ∑' d : C[Q,R], f Q R ((d.out : Rat) * (c.out : Rat))
    calc
      _ = ∑' c : C[R,P], (∑ Q ∈ R.powerset, a Q c) * g R c.out := by
        simp only [relativeTruncation, a, f, Subgroup.coe_mul, mul_assoc]
      _ = ∑ Q ∈ R.powerset, ∑' c : C[R,P], a Q c * g R c.out :=
        tsum_sum_mul_right_of_finiteSupport' R.powerset a _ (hcut hRP)
      _ = _ := by
        refine sum_congr rfl fun Q hQ => ?_
        simp only [a, mul_assoc, tsum_mul_left, term, (hregroup (mem_powerset.mp hQ) hRP).2]
  have hswap : (∑ R ∈ P.powerset, ∑ Q ∈ R.powerset, term Q R) =
      ∑ Q ∈ P.powerset, ∑ R ∈ P.powerset.filter (Q ⊆ ·), term Q R := by
    apply sum_comm' (f := fun R Q => term Q R)
    intro R Q
    simp only [mem_filter, mem_powerset]
    exact ⟨fun ⟨hRP, hQR⟩ => ⟨⟨hRP, hQR⟩, hQR.trans hRP⟩, fun ⟨h, _⟩ => h⟩
  have hcollect (Q : Finset Roots) (hQ : Q ∈ P.powerset) :
      (∑ R ∈ P.powerset.filter (Q ⊆ ·), term Q R) =
        (-1 : ℂ) ^ (P.card - Q.card) *
          ∑' c : C[Q,P], CT[Q] φ (((c.out : Rat) : Points) * x) *
            (τ̂[Q,P] (H₀ (((c.out : Rat) : Points) * x) - (Tp + X)) : ℂ) := by
    let w (R : Finset Roots) (c : C[Q,P]) :=
      (-1 : ℂ) ^ (R.card - Q.card) * (f Q R c.out * g R c.out)
    have hs (R : Finset Roots) (hR : R ∈ P.powerset.filter (Q ⊆ ·)) : Summable (w R) := by
      obtain ⟨hRP, hQR⟩ := mem_filter.mp hR
      exact (summable_of_hasFiniteSupport (hregroup hQR (mem_powerset.mp hRP)).1).mul_left _
    calc
      _ = ∑ R ∈ P.powerset.filter (Q ⊆ ·), ∑' c, w R c := by
        exact sum_congr rfl fun _ _ => tsum_mul_left.symm
      _ = ∑' c, ∑ R ∈ P.powerset.filter (Q ⊆ ·), w R c :=
        (Summable.tsum_finsetSum hs).symm
      _ = ∑' c : C[Q,P], (-1 : ℂ) ^ (P.card - Q.card) *
            (CT[Q] φ (((c.out : Rat) : Points) * x) *
              (τ̂[Q,P] (H₀ (((c.out : Rat) : Points) * x) - (Tp + X)) : ℂ)) := by
        refine tsum_congr fun c => ?_
        let y := H₀ (((c.out : Rat) : Points) * x) - Tp
        have he := ArthurRelative.tauHat_sub_eq_sum_gammaPrime hG hi hν D (mem_powerset.mp hQ)
          hPs y X
        rw [← sub_sub]
        change _ = (-1 : ℂ) ^ (P.card - Q.card) *
          (CT[Q] φ (((c.out : Rat) : Points) * x) * (τ̂[Q,P] (y - X) : ℂ))
        rw [mul_left_comm, he, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        change (-1 : ℂ) ^ (R.card - Q.card) *
          ((CT[Q] φ (((c.out : Rat) : Points) * x) * (τ̂[Q,R] y : ℂ)) * (Γ'[R,P] y X : ℂ)) = _
        ring
      _ = _ := tsum_mul_left
  change _ = ∑ R ∈ P.powerset, ∑' c : C[R,P], Λ[R] φ (((c.out : Rat) : Points) * x) * g R c.out
  rw [sum_congr rfl hexpand, hswap, sum_congr rfl hcollect]
  rfl

end Langlands.Global.ArthurTruncation
