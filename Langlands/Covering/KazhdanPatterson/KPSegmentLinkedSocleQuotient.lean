import Langlands.Covering.KazhdanPatterson.KPSegmentCommutationDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleJuxtaposed
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleOverlap
import Langlands.Covering.KazhdanPatterson.KPSegmentPrecedenceDuality
import Langlands.Representation.Classification.HeadTargetTransport

/-! # The irreducible quotient of a reversed product of linked segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "𝓡ᵛ" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε.inverse

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

set_option hygiene false in
local notation "Char" s:max => (Subgroup.center (𝒢 s).Extension →* ℂˣ)

variable (hn hA K H c D ε) in
/-- Smooth duality carries segment socles to the socles of dual segments, with both characters
inverted. This is the socle part of the formulas in Proposition 7.2 of Kaplan, Lapid and Zou. -/
def KPSegmentSocleContragredientFor : Prop :=
  ∀ (A : Seg) (ω : Char A.val.degree) (Z : 𝓡 A.val.degree),
    IsKPSegmentSocle hn hA K H c D ε A.val ω Z →
    letI := (D A.val.degree).topology
    letI := (D A.val.degree).isTopologicalGroup
    IsKPSegmentSocle hn hA K H c D ε.inverse A.contragredient.val ω⁻¹ Z.contragredient

omit [NeZero n] in
/-- The segment contragredient formulas imply the corresponding statement for socles. -/
theorem KPSegmentSocleContragredientFor.of_formulas
    (h : ∀ A : Seg, KPSegmentContragredientFormulas hn hA K H c D ε A) :
    KPSegmentSocleContragredientFor hn hA K H c D ε :=
  fun A ω Z hZ => (h A).2 ω |>.2.1 Z hZ

omit [NeZero n] in
set_option maxHeartbeats 1000000 in
/-- The smooth dual of an induced pair of admissible irreducible factors is the induced pair of
smooth duals in the same block order, with inverse characters. The product is admissible. -/
theorem IsKPPairProduct.contragredient {N a b : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = N}
    {X : 𝓡 a} {Y : 𝓡 b} {ω : Char N} {P : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) ha hb h X Y ω P)
    (haX : letI := (D a).topology; X.obj.IsAdmissible)
    (haY : letI := (D b).topology; Y.obj.IsAdmissible)
    (hiX : letI := (D a).topology; X.obj.IsIrreducible)
    (hiY : letI := (D b).topology; Y.obj.IsIrreducible) :
    letI := (D N).topology
    letI := (D N).isTopologicalGroup
    IsKPPairProduct (hn := hn) (hA := hA) ha hb h
      (letI := (D a).topology; letI := (D a).isTopologicalGroup; X.contragredient)
      (letI := (D b).topology; letI := (D b).isTopologicalGroup; Y.contragredient)
      ω⁻¹ P.contragredient ∧ P.obj.IsAdmissible := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  let _ : IsTopologicalGroup (𝒢 N).Extension := (D N).isTopologicalGroup
  obtain ⟨hd, had⟩ := IsKPInducedProduct.contragredient
    (blockPairFamily_pred (fun s (V : 𝓡 s) => letI := (D s).topology; V.obj.IsAdmissible)
      ha hb h haX haY)
    (blockPairFamily_pred (fun s (V : 𝓡 s) => letI := (D s).topology; V.obj.IsIrreducible)
      ha hb h hiX hiY) hP
  rw [kpBlockContragredient_blockPairFamily] at hd
  exact ⟨hd, had⟩

private abbrev RankedClass :=
  Σ r : ℕ, letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (𝒢 r).Extension

local notation "dualClass" =>
  (KPSegment.supportClassContragredient (D := D) : RankedClass (D := D) → RankedClass (D := D))

omit [NeZero n] in
private theorem dualClass_bidual_of_mem_support (A : Seg) {x : RankedClass (D := D)}
    (hx : x ∈ A.val.support) : dualClass (dualClass x) = x := by
  obtain ⟨i, rfl⟩ := hx
  let _ : TopologicalSpace (𝒢 A.val.rank).Extension := (D A.val.rank).topology
  let _ : IsTopologicalGroup (𝒢 A.val.rank).Extension := (D A.val.rank).isTopologicalGroup
  have ha := A.val.member_isAdmissible i A.base_isAdmissible
  apply congrArg (Sigma.mk A.val.rank)
  exact (SmoothRep.isoClass_eq_iff _ _).mpr ⟨(SmoothRep.bidualIso
    (kpCover_compactOpenCofinal (𝒢 A.val.rank) (D A.val.rank)) (A.val.member i).obj ha).symm⟩

omit [NeZero n] in
private theorem dual_support_inter (A B : Seg) :
    A.contragredient.val.support ∩ B.contragredient.val.support =
      dualClass '' (A.val.support ∩ B.val.support) := by
  simp only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient]
  apply Set.Subset.antisymm _ (Set.image_inter_subset _ _ _)
  rintro z ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  have he' : y = x := (dualClass_bidual_of_mem_support B hy).symm.trans
    ((congrArg dualClass he).trans (dualClass_bidual_of_mem_support A hx))
  have hy' : x ∈ B.val.support := he' ▸ hy
  exact ⟨x, ⟨hx, hy'⟩, rfl⟩

omit [NeZero n] in
private theorem dual_support_union {A B U : Seg}
    (hU : U.val.support = A.val.support ∪ B.val.support) :
    U.contragredient.val.support = B.contragredient.val.support ∪ A.contragredient.val.support := by
  simp only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, hU,
    Set.image_union, Set.union_comm]

omit [NeZero n] in
private theorem head_of_dual_socle {N : ℕ} {P W : 𝓡 N}
    (hP : letI := (D N).topology; P.obj.IsAdmissible)
    (hW : letI := (D N).topology; W.obj.IsAdmissible)
    (hs : letI := (D N).topology; letI := (D N).isTopologicalGroup
      Classification.IsIrreducibleSocle P.obj.contragredient.representation
        W.obj.contragredient.representation) :
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation W.obj.representation := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  let _ : IsTopologicalGroup (𝒢 N).Extension := (D N).isTopologicalGroup
  have hG := kpCover_compactOpenCofinal (𝒢 N) (D N)
  have hPv := (SmoothRep.isAdmissible_contragredient_iff hG P.obj).mpr hP
  have hh := Classification.IsIrreducibleSocle.admissible_contragredient hG hPv hs
  have hh' := Classification.IsIrreducibleHead.of_equiv
    (SmoothRep.equivOfIso (SmoothRep.bidualIso hG P.obj hP).symm) hh
  exact hh'.of_targetEquiv (SmoothRep.equivOfIso (SmoothRep.bidualIso hG W.obj hW).symm)

omit [NeZero n] in
private theorem head_of_dual_socle_cast {s N : ℕ} (h : s = N) {P : 𝓡 N} {X : 𝓡 s}
    (hP : letI := (D N).topology; P.obj.IsAdmissible)
    (hX : letI := (D s).topology; X.obj.IsAdmissible)
    (hs : letI := (D N).topology; letI := (D N).isTopologicalGroup
      Classification.IsIrreducibleSocle P.obj.contragredient.representation
        (Eq.ndrec (motive := fun r => 𝓡ᵛ r)
          (letI := (D s).topology; letI := (D s).isTopologicalGroup; X.contragredient)
          h).obj.representation) :
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation
      (Eq.ndrec (motive := fun r => 𝓡 r) X h).obj.representation := by
  cases h
  exact head_of_dual_socle hP hX hs

omit [NeZero n] in
private theorem segment_socle_dual_at_cast_character
    (hdual : KPSegmentSocleContragredientFor hn hA K H c D ε)
    {U : Seg} {N : ℕ} (h : U.val.degree = N) {ω : Char N} {Z : 𝓡 U.val.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε U.val (Eq.ndrec (motive := fun r => Char r) ω h.symm) Z) :
    letI := (D U.val.degree).topology
    letI := (D U.val.degree).isTopologicalGroup
    IsKPSegmentSocle hn hA K H c D ε.inverse U.contragredient.val
      (Eq.ndrec (motive := fun r => Char r) ω⁻¹ h.symm) Z.contragredient := by
  cases h
  exact hdual U ω Z hZ

set_option maxHeartbeats 1500000 in
/-- If `A` precedes `B` with nonempty intersection, the reverse product `Z(B) × Z(A)` has
irreducible head `Z(J) × Z(U)` for segments `J` and `U` with the intersection and union supports.
Both products use the same outer character. -/
theorem KPProductCalculus.isIrreducibleHead_of_reversed_precedes_of_overlap
    (hcalc : KPProductCalculus hn hA K H c D ε.inverse)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε.inverse)
    (hfac : KPTensorFactorsFor hn hA K H c D ε.inverse)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε.inverse)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε.inverse)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hnested : KPNestedSegmentsCommuteFor hn hA K H c D ε.inverse)
    (hdual : KPSegmentSocleContragredientFor hn hA K H c D ε)
    {A B J U : Seg} (hpre : A.Precedes B)
    (hJ : J.val.support = A.val.support ∩ B.val.support)
    (hU : U.val.support = A.val.support ∪ B.val.support)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ωJ : Char J.val.degree} {ωU : Char U.val.degree}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    {ZJ : 𝓡 J.val.degree} {ZU : 𝓡 U.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    (hZJ : IsKPSegmentSocle hn hA K H c D ε J.val ωJ ZJ)
    (hZU : IsKPSegmentSocle hn hA K H c D ε U.val ωU ZU)
    {N : ℕ} (hPdeg : B.val.degree + A.val.degree = N) (hWdeg : J.val.degree + U.val.degree = N)
    {ω : Char N} {P W : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos hPdeg ZB ZA ω P)
    (hW : IsKPPairProduct (hn := hn) (hA := hA) J.val.degree_pos U.val.degree_pos hWdeg ZJ ZU ω W) :
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation W.obj.representation := by
  have hJv : J.contragredient.val.support =
      B.contragredient.val.support ∩ A.contragredient.val.support := by
    rw [Set.inter_comm, dual_support_inter]
    simp only [KPCuspidalSegment.contragredient_val, KPSegment.support_contragredient, hJ]
  obtain ⟨hPv, haP⟩ := IsKPPairProduct.contragredient hP
    (IsKPSegmentSocle.isAdmissible B hZB) (IsKPSegmentSocle.isAdmissible A hZA)
    hZB.isIrreducible hZA.isIrreducible
  obtain ⟨hWv, haW⟩ := IsKPPairProduct.contragredient hW
    (IsKPSegmentSocle.isAdmissible J hZJ) (IsKPSegmentSocle.isAdmissible U hZU)
    hZJ.isIrreducible hZU.isIrreducible
  have hs := hcalc.isIrreducibleSocle_of_precedes_of_overlap hcrit hfac hhead hex hUnique hnested
    (KPCuspidalSegment.isWeaklyEquivalent_of_support_eq rfl) hpre.contragredient hJv
    (dual_support_union hU) (hdual B ωB ZB hZB) (hdual A ωA ZA hZA)
    (hdual J ωJ ZJ hZJ) (hdual U ωU ZU hZU) hPdeg hWdeg hPv hWv
  exact head_of_dual_socle haP haW hs

set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- If `A` precedes `B` and their supports are disjoint, the reverse product `Z(B) × Z(A)`
has irreducible head `Z(U)`, where `U` has the union support and uses the product character. -/
theorem KPProductCalculus.isIrreducibleHead_of_reversed_precedes_of_inter_eq_empty
    (hcalc : KPProductCalculus hn hA K H c D ε.inverse)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε.inverse)
    (hfac : KPTensorFactorsFor hn hA K H c D ε.inverse)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hdual : KPSegmentSocleContragredientFor hn hA K H c D ε)
    {A B U : Seg} (hpre : A.Precedes B)
    (hU : U.val.support = A.val.support ∪ B.val.support)
    (hJ : A.val.support ∩ B.val.support = ∅)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    {ω : Char (B.val.degree + A.val.degree)} {P : 𝓡 (B.val.degree + A.val.degree)}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos rfl ZB ZA ω P) :
    ∃ h : U.val.degree = B.val.degree + A.val.degree,
      ∀ ZU : 𝓡 U.val.degree,
        IsKPSegmentSocle hn hA K H c D ε U.val (Eq.ndrec (motive := fun r => Char r) ω h.symm) ZU →
        letI := (D (B.val.degree + A.val.degree)).topology
        Classification.IsIrreducibleHead P.obj.representation
          (Eq.ndrec (motive := fun r => 𝓡 r) ZU h).obj.representation := by
  have hJv : B.contragredient.val.support ∩ A.contragredient.val.support = ∅ := by
    rw [Set.inter_comm, dual_support_inter, hJ, Set.image_empty]
  let _ : TopologicalSpace (𝒢 A.val.degree).Extension := (D A.val.degree).topology
  let _ : IsTopologicalGroup (𝒢 A.val.degree).Extension := (D A.val.degree).isTopologicalGroup
  let _ : TopologicalSpace (𝒢 B.val.degree).Extension := (D B.val.degree).topology
  let _ : IsTopologicalGroup (𝒢 B.val.degree).Extension := (D B.val.degree).isTopologicalGroup
  let _ : TopologicalSpace (𝒢 (B.val.degree + A.val.degree)).Extension :=
    (D (B.val.degree + A.val.degree)).topology
  let _ : IsTopologicalGroup (𝒢 (B.val.degree + A.val.degree)).Extension :=
    (D (B.val.degree + A.val.degree)).isTopologicalGroup
  have hpair := IsKPPairProduct.contragredient (hn := hn) (hA := hA)
    (K := K) (H := H) (c := c) (D := D) (ε := ε)
    (ha := B.val.degree_pos) (hb := A.val.degree_pos) (h := rfl)
    (X := ZB) (Y := ZA) (ω := ω) (P := P) hP
    (IsKPSegmentSocle.isAdmissible B hZB) (IsKPSegmentSocle.isAdmissible A hZA)
    hZB.isIrreducible hZA.isIrreducible
  have hsdual := hcalc.isIrreducibleSocle_of_precedes_of_inter_eq_empty hcrit hfac hUnique
    (Δ₁ := B.contragredient) (Δ₂ := A.contragredient)
    (ω₁ := ωB⁻¹) (ω₂ := ωA⁻¹) (Z₁ := ZB.contragredient) (Z₂ := ZA.contragredient)
    (hdual B ωB ZB hZB) (hdual A ωA ZA hZA)
    (ω := ω⁻¹) (P := P.contragredient) hpair.1 (δ₁ := B.contragredient)
    (KPCuspidalSegment.isWeaklyEquivalent_of_support_eq rfl) hpre.contragredient
    (U := U.contragredient) (dual_support_union hU) hJv
  obtain ⟨hdeg, hsoc⟩ := hsdual
  refine ⟨hdeg, fun ZU hZU => ?_⟩
  let _ : TopologicalSpace (𝒢 U.val.degree).Extension := (D U.val.degree).topology
  let _ : IsTopologicalGroup (𝒢 U.val.degree).Extension := (D U.val.degree).isTopologicalGroup
  have hZUv := segment_socle_dual_at_cast_character hdual (U := U) hdeg (ω := ω) (Z := ZU) hZU
  have hs := hsoc ZU.contragredient hZUv
  exact head_of_dual_socle_cast hdeg (P := P) (X := ZU) hpair.2
    (IsKPSegmentSocle.isAdmissible U hZU) hs

end Langlands.KazhdanPatterson
