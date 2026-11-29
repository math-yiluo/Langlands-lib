import Langlands.Geometry.Analytic.ClopenPieceLocalization

/-! # Bounded pullbacks on clopen affinoid domains -/

noncomputable section

open Set

universe u

namespace Langlands.Analytic.PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : PresentedAffinoidAlgebra K}
  {C : Set (BanachSpectrum A)} {D : Set (BanachSpectrum B)}
  (hC : IsClopen C) (hD : IsClopen D) (f : BoundedRingHom A B)

local notation "P" => clopenRationalChart C hC
local notation "Q" => clopenRationalChart D hD

private theorem isUnit_composite_clopenIdempotent
    (h : MapsTo (BanachSpectrum.comap f) D C) :
    IsUnit (((Q).baseMap.toBoundedRingHom.comp f).toRingHom (clopenIdempotent C hC)) := by
  let p := (Q).baseMap.toBoundedRingHom.comp f
  let e := clopenIdempotent C hC
  have he := isClopenIdempotent_clopenIdempotent C hC
  have hp : p e = 1 :=
    idempotent_eq_one_of_forall (he.1.map p.toRingHom) fun x =>
      he.2.1 _ (h (comap_mem_of_clopenRationalChart D hD x))
  change IsUnit (p e)
  rw [hp]
  exact isUnit_one

/-- The full bounded pullback from the clopen target chart to the clopen
source chart. It is defined for bounded ring maps, including semilinear maps. -/
def boundedClopenPullback (h : MapsTo (BanachSpectrum.comap f) D C) :
    BoundedRingHom (P).algebra (Q).algebra := by
  letI := (P).baseMap.toAlgHom.toRingHom.toAlgebra
  letI := isLocalization_clopenRationalChart C hC
  let p := (Q).baseMap.toBoundedRingHom.comp f
  let e := clopenIdempotent C hC
  have hunit := isUnit_composite_clopenIdempotent hC hD f h
  let r : (P).algebra →+* (Q).algebra := IsLocalization.Away.lift e hunit
  refine ⟨r, ?_⟩
  obtain ⟨M, hM, hpre⟩ := exists_lift_clopenRationalChart C hC
  obtain ⟨L, hL, hbound⟩ := p.bounded
  refine ⟨L * M, mul_pos hL hM, fun z => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hpre z
  have hr : r ((P).baseMap a) = p a := IsLocalization.Away.lift_eq e hunit a
  rw [hr, mul_assoc]
  exact (hbound a).trans (mul_le_mul_of_nonneg_left ha hL.le)

theorem boundedClopenPullback_apply_baseMap (h : MapsTo (BanachSpectrum.comap f) D C)
    (a : A) :
    boundedClopenPullback hC hD f h ((P).baseMap a) = (Q).baseMap (f a) := by
  let := (P).baseMap.toAlgHom.toRingHom.toAlgebra
  let := isLocalization_clopenRationalChart C hC
  unfold boundedClopenPullback
  exact IsLocalization.Away.lift_eq _ (isUnit_composite_clopenIdempotent hC hD f h) a

/-- The bounded pullback is determined by the square with the two full
section restrictions. -/
theorem boundedClopenPullback_unique (h : MapsTo (BanachSpectrum.comap f) D C)
    (r : BoundedRingHom (P).algebra (Q).algebra)
    (hr : ∀ a, r ((P).baseMap a) = (Q).baseMap (f a)) :
    r = boundedClopenPullback hC hD f h := by
  obtain ⟨_, _, hpre⟩ := exists_lift_clopenRationalChart C hC
  apply BoundedRingHom.ext
  intro z
  obtain ⟨a, rfl, _⟩ := hpre z
  exact (hr a).trans (boundedClopenPullback_apply_baseMap hC hD f h a).symm

/-- A spectral bound for a difference on the clopen source is equivalent
to the bound for the corresponding full restricted sections. -/
theorem spectralBound_clopen_iff (h : MapsTo (BanachSpectrum.comap f) D C)
    (a : A) (b : B) (ε : ℝ) :
    (∀ x ∈ D, x (f a - b) ≤ ε) ↔
      ∀ y : BanachSpectrum (Q).algebra,
        y (boundedClopenPullback hC hD f h ((P).baseMap a) - (Q).baseMap b) ≤ ε := by
  have heval (y : BanachSpectrum (Q).algebra) :
      y (boundedClopenPullback hC hD f h ((P).baseMap a) - (Q).baseMap b) =
        BanachSpectrum.comap (Q).baseMap.toBoundedRingHom y (f a - b) := by
    rw [boundedClopenPullback_apply_baseMap, ← map_sub (Q).baseMap.toAlgHom]
    rfl
  refine ⟨fun hbound y => (heval y).le.trans
    (hbound _ (comap_mem_of_clopenRationalChart D hD y)), fun hbound x hx => ?_⟩
  have hx' : x ∈ (Q).toDomain.locus := by
    change x ∈ (Q).locus
    simpa only [locus_clopenRationalChart] using hx
  obtain ⟨y, hy⟩ := (Q).toDomain.spectrumToLocus_surjective ⟨x, hx'⟩
  have hyx : BanachSpectrum.comap (Q).baseMap.toBoundedRingHom y = x :=
    congrArg Subtype.val hy
  rw [← hyx, ← heval y]
  exact hbound y

end Langlands.Analytic.PresentedAffinoidAlgebra
