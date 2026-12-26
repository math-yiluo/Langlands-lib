import Langlands.Endoscopy.Cover.ChoicePinning
import Langlands.Endoscopy.Cover.LiftSection

/-! # A root extension from a-data and the pinning function of a quasi-split choice -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]

private theorem project_surjective (B : CoverDatum F K T R) (a : R → Kˣ)
    (hgal : ∀ (s : K ≃ₐ[F] K) i, (a (B.act s i) : K) = s (a i : K))
    (hneg : ∀ i, (a (B.neg i) : K) = -(a i : K)) : Function.Surjective B.projection := by
  intro t
  have coord (i : R) : ∃ z ∈ B.fieldUnits i, B.orbitMap i z = B.value i t := by
    by_cases hi : B.Symmetric i
    · let σ := hi.choose
      have hσ : B.act σ i = B.neg i := hi.choose_spec
      have key (z : Kˣ) (he : (z : K) = B.value i t * σ (z : K)) :
          B.orbitMap i z = B.value i t := by
        rw [CoverDatum.orbitMap, dite_eq_left hi]
        exact div_eq_iff_eq_mul.mpr (Units.ext he)
      by_cases h : 1 + (B.value i t : K) = 0
      · have hval : (B.value i t : K) = -1 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
        refine ⟨a i, fun s hs => (hgal s i).symm.trans (by rw [hs]), key _ ?_⟩
        rw [hval, ← hgal, hσ, hneg, neg_mul_neg, one_mul]
      · let z := Units.mk0 _ h
        refine ⟨z, ?_, key z ?_⟩
        · intro s hs
          change s (1 + (B.value i t : K)) = 1 + (B.value i t : K)
          rw [map_add, map_one, B.value_mem_fieldUnits i t s hs]
        · change 1 + (B.value i t : K) = B.value i t * σ (1 + (B.value i t : K))
          rw [map_add, map_one, B.value_inverted i t hσ, mul_add, mul_one,
            mul_inv_cancel₀ (B.value i t).ne_zero, add_comm]
    · exact ⟨B.value i t, B.value_mem_fieldUnits i t, by rw [CoverDatum.orbitMap, dite_eq_right hi]; rfl⟩
  choose z hz using coord
  let p : B.lifts := ⟨(t, fun O => z O.out), fun O => hz O.out⟩
  exact ⟨B.toCover (1, p), rfl⟩

private theorem rootExtension (V : VerticalCharacterStatement.{u,v})
    (B : CoverDatum F K T R) (χ : R → Kˣ → ℂˣ) (hχ : B.IsChi χ)
    (hs : Function.Surjective B.projection) :
    ∃ E : GroupExtension (rootsOfUnity 2 ℂ) B.DoubleCover (Lie.AffinePoints T.toGrp F),
      E.inl = B.inl ∧ E.rightHom = B.projection := by
  obtain ⟨_, hi, _, hf⟩ := V F K T R B χ hχ
  refine ⟨⟨B.inl, B.projection, hi, ?_, hs⟩, rfl, rfl⟩
  apply Subgroup.ext
  intro y
  change (∃ e, B.inl e = y) ↔ B.projection y = 1
  constructor
  · rintro ⟨e, rfl⟩
    exact map_one B.forgetLift
  · intro hy
    obtain ⟨e, he, _⟩ := (hf 1 y).mp (hy.trans (map_one _).symm)
    exact ⟨e, (he.trans (mul_one (B.inl e))).symm⟩

private def forgetTorusIso {S : Scheme.{u}} {T U : CommGroupScheme S} (f : T ≅ U) :
    T.toGrp ≅ U.toGrp where
  hom := CommGroupScheme.groupHom f.hom
  inv := CommGroupScheme.groupHom f.inv
  hom_inv_id := congrArg Additive.toMul f.hom_inv_id
  inv_hom_id := congrArg Additive.toMul f.inv_hom_id

end

set_option maxHeartbeats 1200000 in
theorem choicePinning : ChoicePinningStatement := by
  intro roots diff vert pin maxT change F K _ _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _
    a₀ _ _ d dG dH ℓ pair art jH s₀ sH _ data γH γG c reg hc iso ρ S A hr
  obtain ⟨g, e, gH, eH, _, heH, _⟩ := hc.admissible
  have hT := IsSplitTorus.of_iso (forgetTorusIso e.symm) dG.toSplitPinning.isSplitTorus
  have hU := IsSplitTorus.of_iso (forgetTorusIso eH.symm) dH.toSplitPinning.isSplitTorus
  have hj := maxT F K H data.reductiveH dH c.torusH c.inclusionH gH eH heH
  let f := asIso c.embedding
  obtain ⟨hS, hpin⟩ := pin roots diff vert F K G H c.torus c.torusH c.inclusion c.inclusionH
    f data.reductive data.reductiveH c.isMaximal hj hT hU
  refine ⟨hT, hS, ?_⟩
  intro B
  have hchi : B.IsChi (c.chi ∘ Subtype.val) := by
    let : TopologicalSpace K := ⊥
    obtain ⟨_, hd⟩ := diff roots F K G H c.torus c.torusH c.inclusion c.inclusionH f
      data.reductive data.reductiveH c.isMaximal hj hT hU
    exact (hd c.chi hc.chiDatum).1
  have hs : Function.Surjective B.projection := by
    refine project_surjective B (c.aData ∘ Subtype.val) ?_ ?_
    · intro s i
      exact hc.aDatum.galois s i.val (Finset.mem_sdiff.mp i.property).1
    · intro i
      exact hc.aDatum.neg i.val (Finset.mem_sdiff.mp i.property).1
  obtain ⟨E, hi, hp⟩ := rootExtension vert B _ hchi hs
  obtain ⟨hθ, hP⟩ := hpin c.chi hc.chiDatum
  obtain ⟨huniq, hall⟩ := hP c.point c.aData (deltaI F K A d c.aData c.sT) hc.aDatum hr
  refine ⟨E, hi, hp, hθ, huniq, ?_⟩
  intro P h
  obtain ⟨hb, hcomp⟩ := hall P h
  refine ⟨?_, ?_, ?_⟩
  · change ∀ z x, P (E.inl z * x) = ((z : ℂˣ) : ℂ) * P x
    rw [hi]
    exact h.1
  · intro b hc'
    apply (hb b hc'.aDatum _).mpr
    exact change F K W L aL D' q G H a₀ d dG dH ℓ pair art jH s₀ sH data γH γG c b reg hc hc'
  · rw [hp]
    exact hcomp

end Langlands.Endoscopy.Cover
