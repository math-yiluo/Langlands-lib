import Langlands.AllFieldBZ.Representation.Classification.SegmentTruncationObstruction
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductContragredient
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! Twisted smooth duality on segments, their heads and products. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

open Langlands.GeneralLinear Langlands.AllFieldBZ.Classification
open Langlands.AllFieldBZ.Classification.CuspidalProductContragredient

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- The involution on cuspidal data obtained by twisting the smooth dual by ν. -/
def dualShift (ρ : T.CuspidalDatum.{uV,uF}) := (dualDatum ρ).twist 1

@[simp] theorem dualShift_involutive (ρ : T.CuspidalDatum.{uV,uF}) :
    dualShift (dualShift ρ) = ρ := by
  simp [dualShift, dualDatum_twist, dualDatum_dualDatum, CuspidalDatum.twist_twist]

namespace Segment

/-- The segment from ν times the dual of the last member to ν times the dual of the base. -/
def twistedDual (Δ : Segment.{uV,uF} T) : Segment.{uV,uF} T where
  base := dualShift Δ.last
  length := Δ.length
  length_pos := Δ.length_pos

@[simp]
theorem twistedDual_length (Δ : Segment.{uV,uF} T) : Δ.twistedDual.length = Δ.length := rfl

@[simp]
theorem twistedDual_rank (Δ : Segment.{uV,uF} T) : Δ.twistedDual.rank = Δ.rank := rfl

@[simp]
theorem twistedDual_degree (Δ : Segment.{uV,uF} T) : Δ.twistedDual.degree = Δ.degree := rfl

/-- The order of the members is reversed by duality. -/
theorem twistedDual_member (Δ : Segment.{uV,uF} T) (i : ℕ) (hi : i < Δ.length) :
    Δ.twistedDual.member i = dualShift (Δ.member (Δ.length - 1 - i)) := by
  have hs : ((Δ.length - 1 - i : ℕ) : ℝ) + (i : ℝ) =
      ((Δ.length - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : i ≤ Δ.length - 1))
  simp only [member, twistedDual, last, dualShift, dualDatum_twist, CuspidalDatum.twist_twist]
  congr 1
  linarith

@[simp]
theorem twistedDual_last (Δ : Segment.{uV,uF} T) : Δ.twistedDual.last = dualShift Δ.base := by
  rw [last, twistedDual_length, twistedDual_member Δ (Δ.length - 1) (by have := Δ.length_pos; omega)]
  simp

@[simp]
theorem twistedDual_twistedDual (Δ : Segment.{uV,uF} T) : Δ.twistedDual.twistedDual = Δ := by
  have hb : Δ.twistedDual.twistedDual.base = Δ.base := by
    change dualShift Δ.twistedDual.last = Δ.base
    rw [twistedDual_last, dualShift_involutive]
  cases Δ
  simp only [twistedDual, Segment.mk.injEq] at hb ⊢
  exact ⟨hb, trivial⟩

/-- Twisted duality acts pointwise on the support. -/
theorem twistedDual_support (Δ : Segment.{uV,uF} T) :
    Δ.twistedDual.support = dualShift '' Δ.support := by
  ext ρ
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Δ.member (Δ.length - 1 - i), ⟨_, by have := Δ.length_pos; omega, rfl⟩, ?_⟩
    exact (twistedDual_member Δ i hi).symm
  · rintro ⟨ρ, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨Δ.length - 1 - i, ?_, ?_⟩
    · change Δ.length - 1 - i < Δ.length
      have := Δ.length_pos
      omega
    rw [twistedDual_member Δ _ (by have := Δ.length_pos; omega)]
    congr 2
    omega

/-- The support formula extends to optional segments. -/
theorem optionalSupport_twistedDual (A : Option (T.Segment.{uV, uF})) :
    optionalSupport (A.map twistedDual) = dualShift '' optionalSupport A := by
  cases A with
  | none => simp only [Option.map_none, optionalSupport, Set.image_empty]
  | some E => exact twistedDual_support E

/-- A terminal truncation becomes an initial truncation after endpoint reversal. -/
theorem IsTerminalTruncation.twistedDual {A : Option (T.Segment.{uV, uF})}
    {Δ : T.Segment.{uV, uF}} (h : IsTerminalTruncation A Δ) :
    IsInitialTruncation (A.map Segment.twistedDual) Δ.twistedDual := by
  cases A with
  | none => trivial
  | some E =>
    change E.support ⊆ Δ.support ∧ Δ.last ∈ E.support at h
    change E.twistedDual.support ⊆ Δ.twistedDual.support ∧ Δ.twistedDual.base ∈ E.twistedDual.support
    rw [twistedDual_support E, twistedDual_support Δ]
    exact ⟨Set.image_mono h.1, Set.mem_image_of_mem dualShift h.2⟩

end Segment

variable (T)

/-- The actual twisted dual of a smooth representation. -/
def shiftedContragr {n : ℕ}
    (π : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear n F.Carrier)) :
    letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear n F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  SmoothRep.of (twist (T.determinantPowerCharacter n 1) π.contragredient.representation)
    ((isSmooth_twist_iff _ _ (T.isOpen_ker_determinantPowerCharacter n 1)).mpr
      π.contragredient.isSmooth)

theorem shiftedContragr_irreducible {n : ℕ} :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier),
      π.IsIrreducible → (T.shiftedContragr π).IsIrreducible := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro π hi
  have ha := (CuspidalSupport.cuspidalEmbedding.{uF,max uF uV} F T n π hi).1
  exact (isIrreducible_twist_iff (T.determinantPowerCharacter n 1)
    π.contragredient.representation).mpr
    ((SmoothRep.isIrreducible_contragredient_iff (compactOpen_cofinal_allFieldBZ F T n) π ha).mpr hi)

private theorem shiftedContragr_inducedIso {k n : ℕ}
    (ρ : Fin k → T.CuspidalDatum.{uV,uF}) (hn : ∑ i, (ρ i).rank = n) :
    letI := T.topology
    ∀ A : ∀ i, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (ρ i).rank),
      Nonempty (T.shiftedContragr (T.cuspidalProductInduced ρ hn A) ≅
        T.cuspidalProductInduced (twistedDualData 1 ρ) hn (fun i => twistedDualRep T 1 (A i))) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro A
  obtain ⟨e⟩ := nonempty_twistedDual_cuspidalProductEquiv 1 ρ hn A
  exact ⟨SmoothRep.mkIso e.symm⟩

private theorem representedIso (Γ : T.Segment.{uV,uF})
    (ρ : Fin Γ.length → T.CuspidalDatum.{uV,uF}) (he : ρ = fun i => Γ.member i.rev)
    (hn : ∑ i, (ρ i).rank = Γ.degree) :
    letI := T.topology
    ∀ (A : ∀ i, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (ρ i).rank))
      (B : SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Γ.rank)),
      (∀ i, (ρ i).IsRepresentedBy (A i)) → Γ.base.IsRepresentedBy B →
      Nonempty (T.cuspidalProductInduced ρ hn A ≅ T.segmentInducedDown Γ B) := by
  let := T.topology
  subst ρ
  intro A B hA hB
  exact ⟨T.cuspidalProductInducedIsoOfRepresented hn hA
    (fun i => T.segmentFactor_isRepresentedBy Γ hB i.rev)⟩

private theorem shiftedContragr_segmentEquiv (Δ : T.Segment.{uV,uF}) :
    letI := T.topology
    ∀ (A B : SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)),
      Δ.base.IsRepresentedBy A → Δ.twistedDual.base.IsRepresentedBy B →
      Nonempty (T.shiftedContragr (T.segmentInduced Δ A) ≅ T.segmentInducedDown Δ.twistedDual B) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup Δ.degree
  intro A B hA hB
  let ρ := fun i : Fin Δ.length => Δ.member i
  have hn : ∑ i, (ρ i).rank = Δ.degree := by simp [ρ, Segment.member, Nat.mul_comm]
  obtain ⟨e⟩ := shiftedContragr_inducedIso T ρ hn (T.segmentFactor Δ A)
  let σ := fun i : Fin Δ.twistedDual.length => Δ.twistedDual.member i.rev
  have he : twistedDualData 1 ρ = σ := by
    funext i
    symm
    change Δ.twistedDual.member i.rev = dualShift (Δ.member i)
    rw [Segment.twistedDual_member _ _ i.rev.isLt]
    rw [show Δ.length - 1 - (i.rev : ℕ) = i.val by simp only [Fin.val_rev]; omega]
  obtain ⟨E⟩ := representedIso T Δ.twistedDual (twistedDualData 1 ρ) he hn
    (fun i => twistedDualRep T 1 (T.segmentFactor Δ A i)) B
    (fun i => twistedDualRep_represents 1 (T.segmentFactor_isRepresentedBy Δ hA i)) hB
  exact ⟨e.trans E⟩

/-- Dualizing the head quotient embeds its twisted dual into the decreasing
induction of the transformed segment. Its strong socle identifies this embedding. -/
theorem shiftedContragr_head (Δ : T.Segment.{uV,uF}) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier),
      T.IsSegmentHead Δ π → T.IsSegmentHead Δ.twistedDual (T.shiftedContragr π) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup Δ.degree
  rintro π ⟨A, hA, hi, q, hq, _⟩
  obtain ⟨σ, hσ⟩ := segmentHeadExistence T Δ.twistedDual
  obtain ⟨B, hB, _⟩ := id hσ
  have hs := (segmentOppositeEndpoints T Δ.twistedDual B hB σ).2.mp hσ
  obtain ⟨E⟩ := shiftedContragr_segmentEquiv T Δ A B hA hB
  let g := SmoothRep.equivOfIso E
  let qv := SmoothRep.contragredientHom (SmoothRep.ofHom (A := T.segmentInduced Δ A) (B := π) q)
  let j := g.toIntertwiningMap.comp
    (twistIntertwining (T.determinantPowerCharacter Δ.degree 1) (SmoothRep.hom qv))
  have hj : Function.Injective j := g.injective.comp (contragredientMap_injective_of_surjective q hq)
  obtain ⟨f⟩ := hs.nonempty_equiv_of_subrepresentation (shiftedContragr_irreducible.{uF,uV} T π hi) j hj
  exact (segmentOppositeEndpoints T Δ.twistedDual B hB _).2.mpr (hs.of_targetEquiv f.symm)

private theorem shiftedContragr_subquotient {n : ℕ} :
    letI := T.topology
    ∀ {π P : SmoothRep.{0,uF,uV} ℂ (GeneralLinear n F.Carrier)},
      SmoothRep.IsSubquotient π P →
      SmoothRep.IsSubquotient (T.shiftedContragr π) (T.shiftedContragr P) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro π P h
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  let χ := T.determinantPowerCharacter n 1
  let j : T.shiftedContragr π ⟶ T.shiftedContragr C :=
    SmoothRep.ofHom (twistIntertwining χ (SmoothRep.hom (SmoothRep.contragredientHom q)))
  let p : T.shiftedContragr P ⟶ T.shiftedContragr C :=
    SmoothRep.ofHom (twistIntertwining χ (SmoothRep.hom (SmoothRep.contragredientHom i)))
  exact Langlands.Classification.CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
    j (contragredientMap_injective_of_surjective _ hq) p
    (contragredientMap_surjective_of_injective_of_compact_cofinal
      (compactOpen_cofinal_allFieldBZ F T n) C.isSmooth P.isSmooth _ hi)

private theorem shiftedContragr_productIso {n : ℕ} (B : BlockShape n) :
    letI := T.topology
    ∀ P : ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size i) F.Carrier),
      (∀ i, (P i).IsAdmissible) →
      Nonempty (T.shiftedContragr ((T.normalizedProductInductionFunctor B).obj P) ≅
        (T.normalizedProductInductionFunctor B).obj (fun i => T.shiftedContragr (P i))) := by
  let := T.topology
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => T.generalLinearTopologicalGroup k
  intro P ha
  obtain ⟨e⟩ := nonempty_contragredient_productEquiv T B (fun i => (P i).representation) ha
  obtain ⟨e'⟩ := nonempty_twist_productEquiv T B 1
    (fun i => smoothContragredient (P i).representation)
  exact ⟨SmoothRep.mkIso ((twistEquiv (T.determinantPowerCharacter n 1) e).trans e')⟩

namespace SegmentProductDatum

variable {T} {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n)

/-- Apply the twisted dual in each block, keeping the labels fixed. -/
def twistedDual : SegmentProductDatum.{uV,uF} T n where
  length := d.length
  segments i := (d.segments i).twistedDual
  degree_sum := d.degree_sum
  blocks := letI := T.topology; fun i => T.shiftedContragr (d.blocks i)

theorem twistedDual_heads (hd : ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)) :
    ∀ i, T.IsSegmentHead (d.twistedDual.segments i) (d.twistedDual.blocks i) :=
  fun i => shiftedContragr_head T (d.segments i) (d.blocks i) (hd i)

/-- Twisted duality sends subquotients of a product of special heads to
subquotients of the product of the transformed blocks. -/
theorem twistedDual_subquotient (hd : ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier),
      SmoothRep.IsSubquotient π d.induced →
      SmoothRep.IsSubquotient (T.shiftedContragr π) d.twistedDual.induced := by
  let := T.topology
  intro π h
  have ha (i : Fin d.length) : (d.blocks i).IsAdmissible := by
    obtain ⟨A, _, hi, _⟩ := hd i
    exact (CuspidalSupport.cuspidalEmbedding.{uF,max uF uV} F T _ (d.blocks i) hi).1
  obtain ⟨e⟩ := shiftedContragr_productIso T d.shape d.blocks ha
  exact SmoothRep.IsSubquotient.of_iso_right (shiftedContragr_subquotient T h) e

end SegmentProductDatum

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData
