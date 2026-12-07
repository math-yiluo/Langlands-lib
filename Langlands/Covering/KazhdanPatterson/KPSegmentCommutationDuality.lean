import Langlands.Covering.KazhdanPatterson.KPSegmentCommutation
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality

/-! # Commutation of segment representations under smooth duality

If the dual segments `Δ₁^∨` and `Δ₂^∨` commute for the inverse coefficient character, then `Δ₁` and
`Δ₂` commute (`KPSegmentsCommute.of_contragredient`), given the contragredient formulas of
Kaplan, Lapid and Zou, Proposition 7.2, for `Δ₁` and `Δ₂` (`KPSegmentContragredientFormulas`). The
smooth dual of a product of admissible irreducible factors is the product of their smooth duals
(`IsKPInducedProduct.contragredient`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth dual of a product of admissible irreducible factors at `ω` is a product of the
smooth duals of the factors at `ω⁻¹`, for the inverse coefficient character; the product is
admissible. -/
theorem IsKPInducedProduct.contragredient {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    (ha : ∀ i : Fin B.length, letI := (D (B.size i)).topology; (π i).obj.IsAdmissible)
    (hi : ∀ i : Fin B.length, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    IsKPInducedProduct hn hA K H c D ε.inverse B hB
        (kpBlockContragredient B ε (fun i => K (B.size i)) H c (fun i => D (B.size i)) π)
        ω⁻¹ P.contragredient ∧
      P.obj.IsAdmissible := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let _ : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  let κ (i : Fin B.length) := K (B.size i)
  let Dᵢ (i : Fin B.length) := D (B.size i)
  have hτv := IsGenuineMetaplecticTensorProduct.contragredient B n (𝒢 r) hn (D r) ε
    κ H c m hA Dᵢ hB π ha hi hτ
  have hτa := IsGenuineMetaplecticTensorProduct.isAdmissible B n (𝒢 r) hn (D r) ε
    κ H c m hA Dᵢ hB π ha hτ
  let E := (ObjectProperty.ι _).mapIso e
  let Ev : P.contragredient ≅ ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).contragredient :=
    ObjectProperty.isoMk _ (SmoothRep.contragredientIso E)
  have hp := kpNormalizedInduction_isAdmissible (𝒢 r) (D r) hn ε B τ hτa
  have hv := kpNormalizedInductionContragredientIso (𝒢 r) (D r) hn ε B τ hτa
  exact ⟨⟨m, τ.contragredient, hτv, ⟨(Ev ≪≫ hv).symm⟩⟩,
    isAdmissible_of_equiv (SmoothRep.equivOfIso E) hp⟩

/-- The factorwise smooth dual of the pair family `(x, y)` is the pair family of the smooth
duals. -/
theorem kpBlockContragredient_blockPairFamily {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (x : 𝓡 a) (y : 𝓡 b) :
    kpBlockContragredient (BlockShape.ofPair a b ha hb h) ε
        (fun i => K ((BlockShape.ofPair a b ha hb h).size i)) H c
        (fun i => D ((BlockShape.ofPair a b ha hb h).size i))
        (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) =
      blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε.inverse)
        ha hb h
        (letI := (D a).topology; letI := (D a).isTopologicalGroup; x.contragredient)
        (letI := (D b).topology; letI := (D b).isTopologicalGroup; y.contragredient) := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i

/-- A predicate on representations holds along the pair family `(x, y)` once it holds for `x` and
for `y`. -/
theorem blockPairFamily_pred {T : ℕ → Sort*} (P : ∀ s, T s → Prop) {N a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (h : a + b = N) {x : T a} {y : T b} (hx : P a x) (hy : P b y) :
    ∀ i, P ((BlockShape.ofPair a b ha hb h).size i) (blockPairFamily ha hb h x y i) := by
  intro i
  exact Fin.cases hx (fun j => Fin.cases hy (fun k => k.elim0) j) i

set_option maxHeartbeats 1000000 in
/-- Two cuspidal segments commute when their dual segments commute for the inverse coefficient
character, given the contragredient formulas of Kaplan, Lapid and Zou, Proposition 7.2, for both
segments. -/
theorem KPSegmentsCommute.of_contragredient {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hseg₁ : KPSegmentContragredientFormulas hn hA K H c D ε Δ₁)
    (hseg₂ : KPSegmentContragredientFormulas hn hA K H c D ε Δ₂)
    (hcomm : KPSegmentsCommute hn hA K H c D ε.inverse Δ₁.contragredient Δ₂.contragredient) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N h h' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  let _ : IsTopologicalGroup (𝒢 N).Extension := (D N).isTopologicalGroup
  let _ : TopologicalSpace (𝒢 Δ₁.val.degree).Extension := (D Δ₁.val.degree).topology
  let _ : IsTopologicalGroup (𝒢 Δ₁.val.degree).Extension := (D Δ₁.val.degree).isTopologicalGroup
  let _ : TopologicalSpace (𝒢 Δ₂.val.degree).Extension := (D Δ₂.val.degree).topology
  let _ : IsTopologicalGroup (𝒢 Δ₂.val.degree).Extension := (D Δ₂.val.degree).isTopologicalGroup
  have hv₁ := (hseg₁.2 ω₁).2.1 Z₁ hZ₁
  have hv₂ := (hseg₂.2 ω₂).2.1 Z₂ hZ₂
  have ha₁ := IsKPSegmentSocle.isAdmissible Δ₁ hZ₁
  have ha₂ := IsKPSegmentSocle.isAdmissible Δ₂ hZ₂
  have hi₁ := IsKPSegmentSocle.isIrreducible hZ₁
  have hi₂ := IsKPSegmentSocle.isIrreducible hZ₂
  obtain ⟨hd₁₂, ha₁₂⟩ := IsKPInducedProduct.contragredient
    (blockPairFamily_pred (fun s (X : 𝓡 s) => letI := (D s).topology; X.obj.IsAdmissible) _ _ _
      ha₁ ha₂)
    (blockPairFamily_pred (fun s (X : 𝓡 s) => letI := (D s).topology; X.obj.IsIrreducible) _ _ _
      hi₁ hi₂) hP₁₂
  obtain ⟨hd₂₁, ha₂₁⟩ := IsKPInducedProduct.contragredient
    (blockPairFamily_pred (fun s (X : 𝓡 s) => letI := (D s).topology; X.obj.IsAdmissible) _ _ _
      ha₂ ha₁)
    (blockPairFamily_pred (fun s (X : 𝓡 s) => letI := (D s).topology; X.obj.IsIrreducible) _ _ _
      hi₂ hi₁) hP₂₁
  rw [kpBlockContragredient_blockPairFamily] at hd₁₂ hd₂₁
  obtain ⟨hj₁₂, hj₂₁, ⟨e⟩⟩ := hcomm ω₁⁻¹ ω₂⁻¹ Z₁.contragredient Z₂.contragredient hv₁ hv₂ h h'
    ω⁻¹ P₁₂.contragredient P₂₁.contragredient hd₁₂ hd₂₁
  have hG := kpCover_compactOpenCofinal (𝒢 N) (D N)
  refine ⟨(SmoothRep.isIrreducible_contragredient_iff hG P₁₂.obj ha₁₂).mp hj₁₂,
    (SmoothRep.isIrreducible_contragredient_iff hG P₂₁.obj ha₂₁).mp hj₂₁, ⟨?_⟩⟩
  let E := (ObjectProperty.ι _).mapIso e
  exact ObjectProperty.isoMk _ (SmoothRep.bidualIso hG P₁₂.obj ha₁₂ ≪≫
    (SmoothRep.contragredientIso E).symm ≪≫ (SmoothRep.bidualIso hG P₂₁.obj ha₂₁).symm)

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- For the Kazhdan–Patterson covers, two cuspidal segments commute when their dual segments
commute for the inverse coefficient character. -/
theorem kpSegmentsCommute_of_contragredient
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε}
    (hcomm : KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D
      ε.inverse Δ₁.contragredient Δ₂.contragredient) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ := by
  have h₁ := kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε Δ₁
  have h₂ := kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε Δ₂
  exact KPSegmentsCommute.of_contragredient h₁ h₂ hcomm

end Family

end Langlands.KazhdanPatterson
