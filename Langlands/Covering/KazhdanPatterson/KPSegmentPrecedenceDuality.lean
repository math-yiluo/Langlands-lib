import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPCuspidalSegmentDuality
import Langlands.Covering.KazhdanPatterson.KPFiniteTwistSegment
import Langlands.Covering.KazhdanPatterson.KPSegmentAlignment

/-! # Reversing genuine segment precedence under smooth duality -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

private abbrev PrecSegment := KPCuspidalSegment.{u, u} hn hA K H c D ε

private abbrev PrecRankedClass :=
  Σ r : ℕ, letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (σ r).Extension

local notation "Segment" =>
  (PrecSegment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))
local notation "RankedClass" => (PrecRankedClass (K := K) (H := H) (c := c) (D := D))
local notation "dualClass" =>
  (KPSegment.supportClassContragredient (D := D) : RankedClass → RankedClass)
local notation "twistClass" => (KPSegment.supportClassDeterminantTwist hn K H c D)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem inverse_character_power {χ : Fˣ →* ℂˣ} (hχ : ∀ x, χ x ^ n = 1) :
    ∀ x, χ⁻¹ x ^ n = 1 := fun x => by rw [MonoidHom.inv_apply, inv_pow, hχ, inv_one]

namespace KPCuspidalSegment

/-- Precedence depends only on the two ranked supports. -/
theorem Precedes.of_support_eq {Δ Ξ Δ' Ξ' : Segment} (h : Δ.Precedes Ξ)
    (ha : Δ.val.support = Δ'.val.support) (hb : Ξ.val.support = Ξ'.val.support) :
    Δ'.Precedes Ξ' := by
  obtain ⟨⟨h₁, h₂, C, hC⟩, A, a, l, hl, hA, hB, hlt, hlt', hle⟩ := h
  rw [ha, hb] at h₁ h₂ hC
  exact ⟨⟨h₁, h₂, C, hC⟩, A, a, l, hl, hA.trans ha, hB.trans hb, hlt, hlt', hle⟩

/-- Weak precedence depends only on the two ranked supports. -/
theorem WeaklyPrecedes.of_support_eq {Δ Ξ Δ' Ξ' : Segment} (h : Δ.WeaklyPrecedes Ξ)
    (ha : Δ.val.support = Δ'.val.support) (hb : Ξ.val.support = Ξ'.val.support) :
    Δ'.WeaklyPrecedes Ξ' := by
  obtain ⟨A, ⟨B, C, hr, hB, hC, hstart, hlength, hbases⟩, hprec⟩ := h
  exact ⟨A, ⟨B, C, hr, hB.trans ha, hC, hstart, hlength, hbases⟩,
    hprec.of_support_eq rfl hb⟩

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Weakly equivalent segments have supports related by a finite determinant
twist when the reducibility exponent is unique on each base. -/
theorem IsWeaklyEquivalent.exists_determinantTwist_support {Δ Ξ : Segment}
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε)
    (h : Δ.IsWeaklyEquivalent Ξ) :
    ∃ (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1), Ξ.val.support = twistClass χ hχ '' Δ.val.support := by
  obtain ⟨⟨⟨r, hr, ρ, s, a, l, hl⟩, hρ⟩, ⟨⟨r', hr', ρ', s', a', l', hl'⟩, hρ'⟩,
    hrEq, hΔ, hΞ, haEq, hlEq, hbases⟩ := h
  change r = r' at hrEq
  change a = a' at haEq
  change l = l' at hlEq
  subst r' a' l'
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  obtain ⟨χ, hχ, ⟨e⟩⟩ := hbases
  have ht := IsKPReducibilityExponent.determinantTwist hn K H c D ε χ hχ hA hr ρ hρ.2
  have ht' := IsKPReducibilityExponent.of_baseIso hn K H c D ε hA hr e ht
  have hs : s = s' := hunique hr hρ'.1.1 ht' hρ'.2
  subst s'
  let A : KPSegment.{u, u, u} σ D ε := ⟨r, hr, ρ, s, a, l, hl⟩
  let B : KPSegment.{u, u, u} σ D ε := ⟨r, hr', ρ', s, a, l, hl'⟩
  have heq : B.support = (A.determinantTwist hn K H c D ε χ hχ).support := by
    let _ : TopologicalSpace (σ (A.determinantTwist hn K H c D ε χ hχ).rank).Extension :=
      (D (A.determinantTwist hn K H c D ε χ hχ).rank).topology
    rw [KPSegment.support, KPSegment.support]
    congr 1
    funext j
    apply congrArg (Sigma.mk r)
    let R := kpRealPowerTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
      (projection_inl (σ r)) ε (s * ((a : ℝ) + j.val))
    exact (SmoothRep.isoClass_eq_iff _ _).mpr ⟨(ObjectProperty.ι _).mapIso (R.mapIso e.symm)⟩
  exact ⟨χ, hχ, hΞ.symm.trans (heq.trans
    ((A.support_determinantTwist hn K H c D ε χ hχ).trans (congrArg (twistClass χ hχ '' ·) hΔ)))⟩

/-- A finite determinant twist of the ranked support presents a weakly
equivalent segment. -/
theorem isWeaklyEquivalent_of_determinantTwist_support {Δ Ξ : Segment}
    {χ : Fˣ →* ℂˣ} (hχ : ∀ x, χ x ^ n = 1)
    (h : Ξ.val.support = twistClass χ hχ '' Δ.val.support) : Δ.IsWeaklyEquivalent Ξ := by
  let E := Δ.determinantTwist hn K H c D ε χ hχ hA
  refine ⟨Δ, E, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · exact (Δ.val.support_determinantTwist hn K H c D ε χ hχ).trans h.symm
  · exact ⟨χ, hχ, ⟨Iso.refl _⟩⟩

set_option maxHeartbeats 1200000 in
/-- Common finite determinant twists preserve precedence of a pair of segments. -/
theorem Precedes.determinantTwist {Δ Ξ : Segment} {χ : Fˣ →* ℂˣ} (hχ : ∀ x, χ x ^ n = 1)
    (h : Δ.Precedes Ξ) :
    (Δ.determinantTwist hn K H c D ε χ hχ hA).Precedes
      (Ξ.determinantTwist hn K H c D ε χ hχ hA) := by
  let f : RankedClass → RankedClass := twistClass χ hχ
  let T (A : Segment) := A.determinantTwist hn K H c D ε χ hχ hA
  have hf : Function.Injective f :=
    (KPSegment.supportClassDeterminantTwist_leftInverse hn K H c D χ hχ (inverse_character_power hχ)).injective
  have hT (A : Segment) : (T A).val.support = f '' A.val.support :=
    A.val.support_determinantTwist hn K H c D ε χ hχ
  obtain ⟨⟨h₁, h₂, C, hC⟩, A, a, l, hl, hA, hB, hlt, hlt', hle⟩ := h
  refine ⟨⟨?_, ?_, T C, ?_⟩, T A, a, l, hl, ?_, ?_, hlt, hlt', hle⟩
  · rw [hT, hT]
    exact fun h => h₁ ((Set.image_subset_image_iff hf).mp h)
  · rw [hT, hT]
    exact fun h => h₂ ((Set.image_subset_image_iff hf).mp h)
  · rw [hT, hT, hT, hC, Set.image_union]
  · rw [hT, hT, hA]
  · change (T (A.interval a l hl)).val.support = (T Ξ).val.support
    rw [hT, hT, hB]

private theorem dualClass_bidual_on_support (Δ : Segment) {x : RankedClass}
    (hx : x ∈ Δ.val.support) : dualClass (dualClass x) = x := by
  obtain ⟨i, rfl⟩ := hx
  let r := Δ.val.rank
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  let V := (Δ.val.member i).obj
  have ha := Δ.val.member_isAdmissible i Δ.base_isAdmissible
  apply congrArg (Sigma.mk r)
  exact (SmoothRep.isoClass_eq_iff _ _).mpr ⟨(SmoothRep.bidualIso
    (kpCover_compactOpenCofinal (σ r) (D r)) V ha).symm⟩

/-- Bidualization fixes the support of a cuspidal segment. -/
theorem support_bidual (Δ : Segment) : Δ.contragredient.contragredient.val.support = Δ.val.support := by
  rw [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient,
    KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, Set.image_image]
  exact (Set.image_congr (fun _ hx => dualClass_bidual_on_support Δ hx)).trans (Set.image_id _)

private theorem dual_image_subset_reflects (Δ Ξ : Segment)
    (h : dualClass '' Δ.val.support ⊆ dualClass '' Ξ.val.support) :
    Δ.val.support ⊆ Ξ.val.support := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
  have he' := congrArg dualClass he
  rw [dualClass_bidual_on_support Ξ hy, dualClass_bidual_on_support Δ hx] at he'
  exact he' ▸ hy

set_option maxHeartbeats 1200000 in
/-- Smooth duality reverses the order of a preceding pair. -/
theorem Precedes.contragredient {Δ Ξ : Segment} (h : Δ.Precedes Ξ) : Ξ.contragredient.Precedes Δ.contragredient := by
  obtain ⟨⟨h₁, h₂, C, hC⟩, A, a, l, hl, hA, hB, hlt, hlt', hle⟩ := h
  let E := (A.interval a l hl).contragredient
  refine ⟨⟨?_, ?_, C.contragredient, ?_⟩, E, A.contragredient.val.start,
    A.val.length, A.val.length_pos, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient] using
      (fun h => h₂ (dual_image_subset_reflects Ξ Δ h))
  · simpa only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient] using
      (fun h => h₁ (dual_image_subset_reflects Δ Ξ h))
  · simp only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, hC, Set.image_union]
    exact Set.union_comm _ _
  · simp only [E, KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, hB]
  · change A.contragredient.val.support = Δ.contragredient.val.support
    simp only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, hA]
  · change 1 - a - (l : ℤ) < 1 - A.val.start - (A.val.length : ℤ)
    omega
  · change 1 - a - (l : ℤ) + (l : ℤ) <
      1 - A.val.start - (A.val.length : ℤ) + (A.val.length : ℤ)
    omega
  · change 1 - A.val.start - (A.val.length : ℤ) ≤ 1 - a - (l : ℤ) + (l : ℤ)
    omega

private theorem dualClass_twist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (x : RankedClass) :
    dualClass (twistClass χ hχ x) = twistClass χ⁻¹ (inverse_character_power hχ) (dualClass x) := by
  obtain ⟨r, q⟩ := x
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  induction q using Quotient.inductionOn with
  | h A =>
    apply congrArg (Sigma.mk r)
    apply (SmoothRep.isoClass_eq_iff _ _).mpr
    let p := projection (σ r)
    let χ₁ := kpDeterminantCharacter p χ
    let χ₂ := kpDeterminantCharacter p χ⁻¹
    have he : χ₁⁻¹ = χ₂ := by
      ext g
      rfl
    let h₁ := isOpen_ker_kpDeterminantCharacter p (D r).continuous_projection n hn χ hχ
    simpa only [he] using (show Nonempty
      ((A.twist χ₁ h₁).contragredient ≅ A.contragredient.twist χ₁⁻¹ _)
        from ⟨A.contragredientTwistIso χ₁ h₁⟩)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth duality preserves weak equivalence of cuspidal segments when the
reducibility exponent of each base is unique. -/
theorem IsWeaklyEquivalent.contragredient {Δ Ξ : Segment}
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε)
    (h : Δ.IsWeaklyEquivalent Ξ) :
    Δ.contragredient.IsWeaklyEquivalent Ξ.contragredient := by
  obtain ⟨χ, hχ, he⟩ := h.exists_determinantTwist_support hunique
  refine isWeaklyEquivalent_of_determinantTwist_support (inverse_character_power hχ) ?_
  simp only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, he,
    Set.image_image]
  exact Set.image_congr (fun x _ => dualClass_twist χ hχ x)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Weak equivalence of the smooth duals implies weak equivalence of the
original segments when the dual and bidual reducibility exponents are
unique. -/
theorem isWeaklyEquivalent_of_contragredient {Δ Ξ : Segment}
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hunique' : KPReducibilityExponentUnique hn hA K H c D ε.inverse.inverse)
    (h : Δ.contragredient.IsWeaklyEquivalent Ξ.contragredient) :
    Δ.IsWeaklyEquivalent Ξ := by
  obtain ⟨χ, hχ, he⟩ := (h.contragredient hunique).exists_determinantTwist_support hunique'
  exact isWeaklyEquivalent_of_determinantTwist_support hχ
    (by simpa only [support_bidual] using he)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- When steps are unique, weak precedence reverses under smooth duality. Inverse twisting
of the first dual support makes the two supports a preceding pair on the dual line. -/
theorem WeaklyPrecedes.contragredient {Δ Ξ : Segment} (hunique : KPReducibilityExponentUnique hn hA K H c D ε)
    (h : Δ.WeaklyPrecedes Ξ) : Ξ.contragredient.WeaklyPrecedes Δ.contragredient := by
  obtain ⟨A, hweak, hprec⟩ := h
  obtain ⟨χ, hχ, he⟩ := hweak.exists_determinantTwist_support hunique
  have hχ' := inverse_character_power hχ
  let Aχ := Δ.determinantTwist hn K H c D ε χ hχ hA
  have ha : A.val.support = Aχ.val.support :=
    he.trans (Δ.val.support_determinantTwist hn K H c D ε χ hχ).symm
  have hp := (hprec.of_support_eq ha rfl).contragredient
  let A' := Δ.contragredient.determinantTwist hn K H c D ε.inverse χ⁻¹ hχ' hA
  have ha' : Aχ.contragredient.val.support = A'.val.support := by
    simp only [Aχ, A', KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient,
      KPCuspidalSegment.determinantTwist_val, KPSegment.support_determinantTwist, Set.image_image]
    exact Set.image_congr (fun x _ => dualClass_twist χ hχ x)
  have hp' := (hp.of_support_eq rfl ha').determinantTwist hχ
  let B' := Ξ.contragredient.determinantTwist hn K H c D ε.inverse χ hχ hA
  have hA' : (A'.determinantTwist hn K H c D ε.inverse χ hχ hA).val.support =
      Δ.contragredient.val.support := by
    have hχ'' := inverse_character_power hχ'
    have hinv := KPSegment.supportClassDeterminantTwist_leftInverse hn K H c D χ⁻¹ hχ' hχ''
    have hcongr : ∀ (ψ : Fˣ →* ℂˣ) (hψ : ∀ x, ψ x ^ n = 1), ψ = χ →
        (twistClass ψ hψ : RankedClass → RankedClass) = twistClass χ hχ := by
      rintro ψ hψ rfl
      rfl
    have hcancel (x : RankedClass) : twistClass χ hχ (twistClass χ⁻¹ hχ' x) = x := by
      rw [← hcongr χ⁻¹⁻¹ hχ'' (inv_inv χ)]
      exact hinv x
    simp only [A', KPCuspidalSegment.determinantTwist_val, KPSegment.support_determinantTwist,
      Set.image_image]
    exact (Set.image_congr (fun x _ => hcancel x)).trans (Set.image_id _)
  refine ⟨B', isWeaklyEquivalent_of_determinantTwist_support hχ ?_, hp'.of_support_eq rfl hA'⟩
  exact Ξ.contragredient.val.support_determinantTwist hn K H c D ε.inverse χ hχ

end KPCuspidalSegment

end Langlands.KazhdanPatterson
