import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.ArthurTruncationCancellationProof
import Langlands.Global.ArthurTruncationCutoffCovariance
import Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime

/-! # The right-translate expansion for relative truncation

Jacquet–Lapid–Rogawski (1999), equation (26), insert the relative cancellation
identity into the truncation of a right translate. The two cutoffs in the `Γ'`
coefficient use the heights of the original and the translated point. This
form of the identity is useful for periods whose right translates do not
preserve the truncation cutoff.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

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
  (hρ : Function.Bijective (ArthurParabolicSpaces.restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Rat" => rationalSubgroup F G
local notation "Pᵣ[" S "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν (S : Set Roots))
local notation "C[" R "," P "]" => NestedCosets (Pᵣ[R]) (Pᵣ[P])
local notation "H₀" => height hi hK hρ
local notation "τ[" R "," S "]" => ArthurRelative.tau hG hi ν D (R : Set Roots) (S : Set Roots)
local notation "τ̂[" S "," P "]" => ArthurRelative.tauHat hG hi ν D (S : Set Roots) (P : Set Roots)
local notation "Λ[" R "," t "]" => relativeTruncation hG hi D hK hρ R t
local notation "CT[" R "]" => constantTerm F i ν (R : Set Roots)

/-- In the right-translate expansion, `Γ'` has displacement `T₂ - T₁ - (H₀(ys) - H₀(y))`. -/
def rightTranslateGammaPrime (R P : Finset Roots) (T₁ T₂ : V T) (y s : Points) : ℤ :=
  ArthurRelative.gammaPrime hG hi ν D R P (H₀ y - T₁)
    (T₂ - T₁ - (H₀ (y * s) - H₀ y))

omit [LocallyOfFiniteType G.X.hom] in
theorem rightTranslateGammaPrime_eq_sum (R P : Finset Roots) (T₁ T₂ : V T) (y s : Points) :
    rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ y s =
      ∑ S ∈ P.powerset.filter (R ⊆ ·),
        (-1) ^ (P.card - S.card) * τ[R,S] (H₀ y - T₁) * τ̂[S,P] (H₀ (y * s) - T₂) := by
  have h : H₀ y - T₁ - (T₂ - T₁ - (H₀ (y * s) - H₀ y)) = H₀ (y * s) - T₂ := by abel
  simp only [rightTranslateGammaPrime, ArthurRelative.gammaPrime, h]

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
private theorem roots_subset {P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi) :
    (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- The two-height `Γ'` coefficient is left invariant under `R(F)`. -/
theorem rightTranslateGammaPrime_rationalParabolic_mul {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (T₁ T₂ : V T) (a : Rat) (ha : a ∈ Pᵣ[R])
    (y s : Points) :
    rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ ((a : Points) * y) s =
      rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ y s := by
  simp only [rightTranslateGammaPrime_eq_sum, mul_assoc]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hSP, hRS⟩ := mem_filter.mp hS
  have hSP' : (S : Set Roots) ⊆ P := coe_subset.mpr (mem_powerset.mp hSP)
  have hRS' : (R : Set Roots) ⊆ S := coe_subset.mpr hRS
  have hP' := roots_subset hG hi hP
  have hS' := hSP'.trans hP'
  rw [tau_rationalParabolic_mul hG hi hν D hK hρ (hRS'.trans hS') hS' T₁ a ha,
    tauHat_rationalParabolic_mul hG hi hν D hK hρ hSP' hP' T₂ a
      (parabolicRationalSubgroup_mono hG hi hν hRS' hS' ha)]

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- In the displacement of `Γ'`, the height difference can be computed after
removing a left factor from `R(𝔸)`. -/
theorem rightTranslateGammaPrime_map_mul {R P : Finset Roots}
    (hRP : R ⊆ P) (hP : P ⊆ simpleFinset ν hG hi) (T₁ T₂ : V T)
    (q : AdelicGroupPoints F (Standard.parabolicScheme i ν (R : Set Roots))) (y s : Points) :
    let a := map F _ G (Standard.parabolicHom i ν (R : Set Roots)) q
    rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ (a * y) s =
      ArthurRelative.gammaPrime hG hi ν D R P (H₀ (a * y) - T₁)
        (T₂ - T₁ - (H₀ (y * s) - H₀ y)) := by
  intro a
  have hR := roots_subset hG hi (hRP.trans hP)
  have hP' := roots_subset hG hi hP
  let hKR := Idempotence.isIwasawaCompact_standard hG hi hν hK hR
  have hproj (g : Points) : toCharacterDual F i ν (R : Set Roots) (H₀ (a * g)) =
      characterLog F _ q + toCharacterDual F i ν (R : Set Roots) (H₀ g) := by
    simp only [a, Idempotence.toCharacterDual_height hG hi hν hK hρ hR, hKR.height_map_mul]
  have hdiff : (H₀ (a * y * s) - H₀ (a * y)) - (H₀ (y * s) - H₀ y) ∈
      ArthurRelative.corootSubspace D (R : Set Roots) := by
    have hker := (parabolicSpacesComparison F G hG T i hi ν hν D (R : Set Roots) hR).2.2.2.1
    change _ ∈ Submodule.span ℝ (D.realCorootsOf (R : Set Roots))
    rw [← hker, LinearMap.mem_ker, map_sub, map_sub, map_sub, mul_assoc, hproj, hproj]
    abel
  rw [rightTranslateGammaPrime_eq_sum, ArthurRelative.gammaPrime]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hSP, hRS⟩ := mem_filter.mp hS
  have hSP' : (S : Set Roots) ⊆ P := coe_subset.mpr (mem_powerset.mp hSP)
  have hRS' : (R : Set Roots) ⊆ S := coe_subset.mpr hRS
  apply congrArg ((-1 : ℤ) ^ (P.card - S.card) * τ[R,S] (H₀ (a * y) - T₁) * ·)
  rw [ArthurRelative.tauHat_eq hG hi D _ hP', ArthurRelative.tauHat_eq hG hi D _ hP']
  congr 1
  apply propext
  refine forall_congr' fun root => forall_congr' fun hroot => ?_
  let w := ArthurRelative.weight hG hi ν D (P : Set Roots) root
  have hvanish : w ((H₀ (a * y * s) - H₀ (a * y)) - (H₀ (y * s) - H₀ y)) = 0 := by
    have hle : ArthurRelative.corootSubspace D (R : Set Roots) ≤ LinearMap.ker w := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, hr, rfl⟩
      apply LinearMap.mem_ker.mpr
      have hne : root ≠ (r : Roots) := fun eq => hroot.2 (eq.symm ▸ hRS' hr)
      simp only [w, ArthurRelative.weight_coroot hG hi D hν hP' hroot.1 r (hSP' (hRS' hr)),
        ite_eq_right hne]
    exact LinearMap.mem_ker.mp (hle hdiff)
  change 0 < w (H₀ (a * y * s) - T₂) ↔
    0 < w (H₀ (a * y) - T₁ - (T₂ - T₁ - (H₀ (y * s) - H₀ y)))
  have he : w (H₀ (a * y * s) - T₂) =
      w (H₀ (a * y) - T₁ - (T₂ - T₁ - (H₀ (y * s) - H₀ y))) := by
    simp only [map_sub] at hvanish ⊢
    linarith
  rw [he]

private def unhattedTerm (R S : Finset Roots) (T₁ : V T)
    (f : Points → ℂ) (x : Points) (a : Rat) : ℂ :=
  f ((a : Points) * x) * (τ[R,S] (H₀ ((a : Points) * x) - T₁) : ℂ)

private def hattedCutoff (S P : Finset Roots) (T₂ : V T) (x s : Points) (a : Rat) : ℂ :=
  (τ̂[S,P] (H₀ ((a : Points) * (x * s)) - T₂) : ℂ)

include hν in
private theorem regroup_cutoffs {R S P : Finset Roots}
    (hRS : R ⊆ S) (hSP : S ⊆ P) (hP : P ⊆ simpleFinset ν hG hi)
    (T₁ T₂ : V T) (x s : Points) (f : Points → ℂ)
    (hf : ∀ a ∈ Pᵣ[R], ∀ y, f ((a : Points) * y) = f y) :
    let a := unhattedTerm hG hi D hK hρ R S T₁ f x
    let b := hattedCutoff hG hi D hK hρ S P T₂ x s
    (Function.support fun c : C[R,P] => a c.out * b c.out).Finite ∧
      (∑' c : C[S,P], (∑' d : C[R,S], a ((d.out : Rat) * (c.out : Rat))) * b c.out) =
        ∑' c : C[R,P], a c.out * b c.out := by
  intro a b
  have hR' := roots_subset hG hi (hRS.trans (hSP.trans hP))
  have hS' := roots_subset hG hi (hSP.trans hP)
  have hP' := roots_subset hG hi hP
  have ha (p : Rat) (hp : p ∈ Pᵣ[R]) (q : Rat) : a (p * q) = a q := by
    simp only [a, unhattedTerm, Subgroup.coe_mul, mul_assoc, hf p hp,
      tau_rationalParabolic_mul hG hi hν D hK hρ hR' hS' T₁ p hp]
  have hb (p : Rat) (hp : p ∈ Pᵣ[S]) (q : Rat) : b (p * q) = b q := by
    simp only [b, hattedCutoff, Subgroup.coe_mul, mul_assoc,
      tauHat_rationalParabolic_mul hG hi hν D hK hρ (coe_subset.mpr hSP) hP' T₂ p hp]
  refine tsum_nestedCosets (Pᵣ[R]) (Pᵣ[S]) (Pᵣ[P])
    (parabolicRationalSubgroup_mono hG hi hν (coe_subset.mpr hRS) hS')
    (parabolicRationalSubgroup_mono hG hi hν (coe_subset.mpr hSP) hP')
    a b ha hb ?_ ?_
  · refine (relative_tauHat_finite hG hi hν D hK hρ hSP hP T₂ (x * s)).subset ?_
    intro c hc hz
    exact hc (by simp only [b, hattedCutoff, hz, Int.cast_zero])
  · intro c
    refine (relative_tau_finite hG hi hν D hK hρ hRS (hSP.trans hP) T₁
      ((c.out : Points) * x)).subset ?_
    intro d hd hz
    exact hd (by simp only [a, unhattedTerm, Subgroup.coe_mul, mul_assoc, hz, Int.cast_zero, mul_zero])

include hν in
/-- On each relative rational coset space the right-translate `Γ'` coefficient has finite support. -/
theorem rightTranslateGammaPrime_support_finite {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (T₁ T₂ : V T) (x s : Points) :
    (Function.support fun c : C[R,P] =>
      rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ ((c.out : Points) * x) s).Finite := by
  let w (S : Finset Roots) (c : C[R,P]) :=
    (-1 : ℤ) ^ (P.card - S.card) * τ[R,S] (H₀ ((c.out : Points) * x) - T₁) *
      τ̂[S,P] (H₀ ((c.out : Points) * (x * s)) - T₂)
  have hterm (S : Finset Roots) (hS : S ∈ P.powerset.filter (R ⊆ ·)) :
      (Function.support (w S)).Finite := by
    obtain ⟨hSP, hRS⟩ := mem_filter.mp hS
    have h := (regroup_cutoffs hG hi hν D hK hρ hRS (mem_powerset.mp hSP) hP
      T₁ T₂ x s (fun _ => 1) (fun _ _ _ => rfl)).1
    apply h.subset
    intro c hc hz
    apply hc
    simp only [unhattedTerm, one_mul, hattedCutoff, ← Int.cast_mul, Int.cast_eq_zero,
      ← mul_assoc] at hz
    dsimp only [w]
    rw [mul_assoc, ← mul_assoc (c.out : Points) x s, hz, mul_zero]
  apply (Set.Finite.biUnion (P.powerset.filter (R ⊆ ·)).finite_toSet
    (fun S hS => hterm S hS)).subset
  intro c hc
  change rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ ((c.out : Points) * x) s ≠ 0 at hc
  rw [rightTranslateGammaPrime_eq_sum] at hc
  simp only [mul_assoc ((c.out : Points)) x s] at hc
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact Set.mem_biUnion hS hne

omit [Mono i.hom.hom.left] in
private theorem constantTerm_rightTranslate (R : Finset Roots) (φ : Points → ℂ) (y s : Points) :
    CT[R] (fun g => φ (g * s⁻¹)) (y * s) = CT[R] φ y := by
  unfold constantTerm AdelicGroupPoints.subgroupConstantTerm
  congr 1
  funext n
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Right translation changes the cutoff in the relative truncation by the difference
of the two Iwasawa heights. The resulting `Γ'` expansion is a finite sum on each
relative rational coset space. -/
def RelativeTruncationRightTranslateStatement : Prop :=
  ∀ (P : Finset Roots), P ⊆ simpleFinset ν hG hi →
  ∀ (φ : Points → ℂ),
    IsLocallyBoundedInvariant (parabolicRationalImage (Standard.parabolicHom i ν (P : Set Roots))) φ →
  ∀ (T₁ T₂ : V T) (x s : Points),
    (∀ R ∈ P.powerset, (Function.support fun c : C[R,P] =>
      Λ[R,T₁] φ ((c.out : Points) * x) *
        (rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ ((c.out : Points) * x) s : ℂ)).Finite) ∧
    Λ[P,T₂] (fun g => φ (g * s⁻¹)) (x * s) =
      ∑ R ∈ P.powerset, ∑' c : C[R,P],
        Λ[R,T₁] φ ((c.out : Points) * x) *
          (rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ ((c.out : Points) * x) s : ℂ)

set_option maxHeartbeats 1300000 in
include hν in
/-- Insert cancellation into the constant term at each upper parabolic, then regroup the
nested rational cosets. -/
theorem relativeTruncationRightTranslate :
    RelativeTruncationRightTranslateStatement hG hi D hK hρ := by
  intro P hP φ hφ T₁ T₂ x s
  refine ⟨fun R _ => (rightTranslateGammaPrime_support_finite hG hi hν D hK hρ hP T₁ T₂ x s).subset
    (fun _ h => Int.cast_ne_zero.mp (right_ne_zero_of_mul h)), ?_⟩
  let a (R S : Finset Roots) := unhattedTerm hG hi D hK hρ R S T₁ (Λ[R,T₁] φ) x
  let b (S : Finset Roots) := hattedCutoff hG hi D hK hρ S P T₂ x s
  have hregroup {R S : Finset Roots} (hRS : R ⊆ S) (hSP : S ⊆ P) :
      (Function.support fun c : C[R,P] => a R S c.out * b S c.out).Finite ∧
      (∑' c : C[S,P],
        (∑' d : C[R,S], a R S ((d.out : Rat) * (c.out : Rat))) * b S c.out) =
        ∑' c : C[R,P], a R S c.out * b S c.out := by
    refine regroup_cutoffs hG hi hν D hK hρ hRS hSP hP T₁ T₂ x s _ ?_
    intro p hp y
    have hR := roots_subset hG hi (hRS.trans (hSP.trans hP))
    have hRP := parabolicRationalSubgroup_mono hG hi hν
      (coe_subset.mpr (hRS.trans hSP)) (roots_subset hG hi hP)
    exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ T₁ hR
      (fun r hr z => hφ.2.2 _ ⟨r, hRP hr, rfl⟩ z) ⟨p, hp⟩ y
  let term (R S : Finset Roots) := (-1 : ℂ) ^ (P.card - S.card) *
    ∑' c : C[R,P], a R S c.out * b S c.out
  have hexpand (S : Finset Roots) (hS : S ∈ P.powerset) :
      (-1 : ℂ) ^ (P.card - S.card) * (∑' c : C[S,P],
        CT[S] (fun g => φ (g * s⁻¹)) ((c.out : Points) * (x * s)) * b S c.out) =
        ∑ R ∈ S.powerset, term R S := by
    have hSP := mem_powerset.mp hS
    have hφS : IsLocallyBoundedInvariant
        (parabolicRationalImage (Standard.parabolicHom i ν (S : Set Roots))) φ := by
      refine ⟨hφ.1, hφ.2.1, ?_⟩
      intro p hp y
      obtain ⟨r, hr, rfl⟩ := hp
      exact hφ.2.2 _ ⟨r, parabolicRationalSubgroup_mono hG hi hν (coe_subset.mpr hSP)
        (roots_subset hG hi hP) hr, rfl⟩ y
    have hc (c : C[S,P]) :
        CT[S] (fun g => φ (g * s⁻¹)) ((c.out : Points) * (x * s)) =
          ∑ R ∈ S.powerset, ∑' d : C[R,S], a R S ((d.out : Rat) * (c.out : Rat)) := by
      rw [← mul_assoc, constantTerm_rightTranslate]
      have h := (truncationCancellation F G T i ν hG hi hν D K hK hρ T₁).2 S
        (mem_powerset.mpr (hSP.trans hP)) φ hφS ((c.out : Points) * x)
      simpa only [a, unhattedTerm, Subgroup.coe_mul, mul_assoc] using h.2.2.symm
    have hfin : (Function.support fun c : C[S,P] => b S c.out).Finite := by
      refine (relative_tauHat_finite hG hi hν D hK hρ hSP hP T₂ (x * s)).subset ?_
      intro c hc hz
      exact hc (by simp only [b, hattedCutoff, hz, Int.cast_zero])
    have hs (R : Finset Roots) : Summable (fun c : C[S,P] =>
        (∑' d : C[R,S], a R S ((d.out : Rat) * (c.out : Rat))) * b S c.out) :=
      summable_of_hasFiniteSupport (hfin.subset fun _ h => right_ne_zero_of_mul h)
    simp only [hc, sum_mul, Summable.tsum_finsetSum (fun R _ => hs R), mul_sum]
    exact sum_congr rfl fun R hR => congrArg (_ * ·) (hregroup (mem_powerset.mp hR) hSP).2
  have hswap : (∑ S ∈ P.powerset, ∑ R ∈ S.powerset, term R S) =
      ∑ R ∈ P.powerset, ∑ S ∈ P.powerset.filter (R ⊆ ·), term R S := by
    apply sum_comm' (f := fun S R => term R S)
    intro S R
    simp only [mem_filter, mem_powerset]
    exact ⟨fun ⟨hSP, hRS⟩ => ⟨⟨hSP, hRS⟩, hRS.trans hSP⟩, fun ⟨h, _⟩ => h⟩
  have hcollect (R : Finset Roots) :
      (∑ S ∈ P.powerset.filter (R ⊆ ·), term R S) =
        ∑' c : C[R,P], Λ[R,T₁] φ ((c.out : Points) * x) *
          (rightTranslateGammaPrime hG hi D hK hρ R P T₁ T₂ ((c.out : Points) * x) s : ℂ) := by
    let w (S : Finset Roots) (c : C[R,P]) :=
      (-1 : ℂ) ^ (P.card - S.card) * (a R S c.out * b S c.out)
    have hs (S : Finset Roots) (hS : S ∈ P.powerset.filter (R ⊆ ·)) : Summable (w S) := by
      obtain ⟨hSP, hRS⟩ := mem_filter.mp hS
      exact (summable_of_hasFiniteSupport (hregroup hRS (mem_powerset.mp hSP)).1).mul_left _
    calc
      _ = ∑ S ∈ P.powerset.filter (R ⊆ ·), ∑' c, w S c :=
        sum_congr rfl (fun _ _ => tsum_mul_left.symm)
      _ = ∑' c, ∑ S ∈ P.powerset.filter (R ⊆ ·), w S c := (Summable.tsum_finsetSum hs).symm
      _ = _ := by
        apply tsum_congr
        intro c
        rw [rightTranslateGammaPrime_eq_sum, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        simp only [w, a, b, unhattedTerm, hattedCutoff, mul_assoc, Int.cast_mul, Int.cast_pow,
          Int.cast_neg, Int.cast_one]
        ring
  change (∑ S ∈ P.powerset, (-1 : ℂ) ^ (P.card - S.card) * (∑' c : C[S,P],
    CT[S] (fun g => φ (g * s⁻¹)) ((c.out : Points) * (x * s)) * b S c.out)) = _
  rw [sum_congr rfl hexpand, hswap]
  exact sum_congr rfl (fun R _ => hcollect R)

end Langlands.Global.ArthurTruncation
