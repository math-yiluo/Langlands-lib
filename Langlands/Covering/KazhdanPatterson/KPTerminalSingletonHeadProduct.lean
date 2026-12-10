import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleQuotient
import Langlands.Covering.KazhdanPatterson.KPInitialSingletonHeadProduct
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality

/-! # The terminal singleton and the head of a two-member segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s
local notation "𝓡ᵛ" s:max => KPFamilyRep K H c ε.inverse D s

variable (hn hA K H c D ε) in
/-- Irreducibility of the ordered product of the heads of `[a+1,a+1]` and `[a,a+1]`
on any cuspidal line. -/
def HasKPTerminalSingletonHeadProducts : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (a : ℤ),
    let A := Δ.interval (a + 1) 1 Nat.one_pos
    let B := Δ.interval a 2 (by decide)
    ∀ {ωX : Subgroup.center (G A.val.degree).Extension →* ℂˣ}
      {ωY : Subgroup.center (G B.val.degree).Extension →* ℂˣ}
      {X : 𝓡 A.val.degree} {Y : 𝓡 B.val.degree},
    IsKPSegmentHead hn hA K H c D ε A.val ωX X →
    IsKPSegmentHead hn hA K H c D ε B.val ωY Y →
    ∀ {w : ℕ} (hw : A.val.degree + B.val.degree = w)
      {ωW : Subgroup.center (G w).Extension →* ℂˣ} {W : 𝓡 w},
    IsKPPairProduct (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
      A.val.degree_pos B.val.degree_pos hw X Y ωW W →
    letI := (D w).topology
    W.obj.IsIrreducible

private theorem interval_contragredient_head
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {a b : ℤ} {l : ℕ} (hl : 0 < l) (hb : 1 - a - (l : ℤ) = b)
    (hseg : KPSegmentContragredientFormulas hn hA K H c D ε (Δ.interval a l hl))
    {ω : Subgroup.center (G (l * Δ.val.rank)).Extension →* ℂˣ}
    {X : 𝓡 (l * Δ.val.rank)}
    (hX : IsKPSegmentHead hn hA K H c D ε (Δ.interval a l hl).val ω X) :
    IsKPSegmentHead hn hA K H c D ε.inverse (Δ.contragredient.interval b l hl).val ω⁻¹
      (letI := (D (l * Δ.val.rank)).topology
       letI := (D (l * Δ.val.rank)).isTopologicalGroup
       X.contragredient) := by
  let _ : TopologicalSpace (G (l * Δ.val.rank)).Extension := (D (l * Δ.val.rank)).topology
  let _ : IsTopologicalGroup (G (l * Δ.val.rank)).Extension :=
    (D (l * Δ.val.rank)).isTopologicalGroup
  let HeadAt (t : ℤ) : Prop :=
    IsKPSegmentHead hn hA K H c D ε.inverse (Δ.contragredient.interval t l hl).val ω⁻¹
      X.contragredient
  exact (congrArg HeadAt hb).mp ((hseg.2 ω).2.2 X hX)

set_option maxHeartbeats 20000 in
set_option maxRecDepth 100 in
private theorem terminalSingletonHeadProducts_of_initial
    (hseg : ∀ Δ, KPSegmentContragredientFormulas hn hA K H c D ε Δ)
    (hinit : HasKPInitialSingletonHeadProducts hn hA K H c D ε.inverse) :
    HasKPTerminalSingletonHeadProducts hn hA K H c D ε := by
  intro Δ a A B ωX ωY X Y hLX hLY w hw ωW W hW
  let _ : TopologicalSpace (G A.val.degree).Extension := (D A.val.degree).topology
  let _ : IsTopologicalGroup (G A.val.degree).Extension := (D A.val.degree).isTopologicalGroup
  let _ : TopologicalSpace (G B.val.degree).Extension := (D B.val.degree).topology
  let _ : IsTopologicalGroup (G B.val.degree).Extension := (D B.val.degree).isTopologicalGroup
  let _ : TopologicalSpace (G w).Extension := (D w).topology
  let _ : IsTopologicalGroup (G w).Extension := (D w).isTopologicalGroup
  let Xv : 𝓡ᵛ A.val.degree := X.contragredient
  let Yv : 𝓡ᵛ B.val.degree := Y.contragredient
  let Wv : 𝓡ᵛ w := W.contragredient
  have hFirst := interval_contragredient_head Δ Nat.one_pos
    (by omega : 1 - (a + 1) - (1 : ℤ) = -(a + 1)) (hseg A) hLX
  have hSecond := interval_contragredient_head Δ (l := 2) (by decide)
    (by omega : 1 - a - (2 : ℤ) = -(a + 1)) (hseg B) hLY
  obtain ⟨hDual, hAdm⟩ := IsKPPairProduct.contragredient hW
    (hLX.isAdmissible A) (hLY.isAdmissible B) (A.head_isIrreducible ωX X hLX)
    (B.head_isIrreducible ωY Y hLY)
  have hAt := @hinit Δ.contragredient (-(a + 1))
  have hForHeads := @hAt (ωX⁻¹) (ωY⁻¹) Xv Yv
  have hForInduction := @hForHeads hFirst hSecond w hw (ωW⁻¹) Wv
  have hWv := hForInduction hDual
  exact (SmoothRep.isIrreducible_contragredient_iff
    (kpCover_compactOpenCofinal (G w) (D w)) W.obj hAdm).mp hWv

end General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {c : ℤ}
  {hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F)}
  {ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F}
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  {D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

include hH hψ in
/-- Smooth duality transfers initial-endpoint irreducibility at the inverse
coefficient character to terminal-endpoint irreducibility. -/
theorem hasKPTerminalSingletonHeadProducts_of_initial
    (hinit : HasKPInitialSingletonHeadProducts hn hA K₀ H c D ε.inverse) :
    HasKPTerminalSingletonHeadProducts hn hA K₀ H c D ε :=
  terminalSingletonHeadProducts_of_initial
    (kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε) hinit

end Langlands.KazhdanPatterson
