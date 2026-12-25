import Langlands.Stabilization.Geometric.LeviCorrespondence
import Langlands.Stabilization.Geometric.LeviRearrangementProof

/-! # Removing the Levis without rational transport -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u e v w r m s

namespace Langlands.Stabilization.Geometric

namespace LeviCorrespondence

private theorem onto_orbit {P I : Type*} {π : I → P} {X : P → LeviWeylAction}
    (labels : OrbitLabels π (fun p => (X p).levis.Orbit)) :
    Function.Surjective π := by
  intro p
  obtain ⟨b⟩ := labels p
  let i := b.symm ⟨(X p).levis.point, MulAction.mem_orbit_self _⟩
  exact ⟨i.val, i.property⟩

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {E : Type e} {D : LeviExtensionSum.{e,v,w,r} E} {C : LeviCorrespondence G D}
    {M : Type m} {a : M → ℂ} {Y : M → LeviRows.{w,r}}

private theorem transport_sum {R : D.Star} {Z : LeviRows.{w,r}} (t : C.Transport R Z) :
    D.aggregate R (C.I R) = Z.sum := by
  unfold LeviExtensionSum.aggregate LeviRows.sum
  rw [← finsum_comp_equiv t.datum]
  apply finsum_congr
  intro d
  rw [t.weight, ← finsum_comp_equiv (t.index d)]
  congr 1
  apply finsum_congr
  intro i
  rw [t.coeff, t.value]

private theorem supported_I (L : C.Classes.{u,e,v,w,r,m,s} a Y)
    (hv : C.VanishingInput) (hy : ∀ j, (Y j).Supported) :
    ∀ R d, (Function.support fun i => D.coeff R d i * C.I R d i).Finite := by
  intro R d
  by_cases h : R ∈ C.matching
  · let x : ↥C.matching := ⟨R, h⟩
    obtain ⟨j, hj⟩ := onto_orbit L.innerLabels (L.star x)
    obtain ⟨t⟩ := L.transport x j hj.symm
    refine ((hy j (t.datum d)).preimage (t.index d).injective.injOn).subset ?_
    intro i hi
    change (Y j).coeff (t.datum d) (t.index d i) * (Y j).value (t.datum d) (t.index d i) ≠ 0
    rwa [← t.coeff, ← t.value]
  · simp [show ∀ i, C.I R d i = 0 from hv R h d]

private theorem supported_S (hl : C.LocalFormula)
    (hi : ∀ R d, (Function.support fun i => D.coeff R d i * C.I R d i).Finite)
    (hb : ∀ R d, (Function.support fun i => D.coeff R d i * D.B R d i).Finite)
    (hq : G.toMultipleGroup.IsQuasiSplit) :
    ∀ R d, (Function.support fun i => D.coeff R d i * C.S R d i).Finite := by
  intro R d
  refine ((hi R d).union (hb R d)).subset ?_
  intro i h
  simp only [Set.mem_union, Function.mem_support] at h ⊢
  rw [hl, ite_eq_left hq, mul_sub]
  exact or_iff_not_imp_left.mpr fun hn => by simpa [not_ne_iff.mp hn] using h

private theorem restrict_I (hv : C.VanishingInput) :
    (∑ᶠ R, D.ratio R * D.aggregate R (C.I R)) =
      ∑ᶠ R : ↥C.matching, D.ratio R.val * D.aggregate R.val (C.I R.val) := by
  rw [finsum_set_coe_eq_finsum_mem C.matching
    (f := fun R => D.ratio R * D.aggregate R (C.I R)), finsum_mem_def]
  apply finsum_congr
  intro R
  by_cases h : R ∈ C.matching
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    simp [LeviExtensionSum.aggregate, show ∀ d i, C.I R d i = 0 from hv R h]

private theorem compare_I (L : C.Classes.{u,e,v,w,r,m,s} a Y) (hv : C.VanishingInput) :
    (∑ᶠ R, D.ratio R * D.aggregate R (C.I R)) = ∑ᶠ j, a j * (Y j).sum := by
  let := D.finiteStar
  have hs := onto_orbit L.starLabels
  let := Finite.of_surjective _ hs
  choose j hj using onto_orbit L.innerLabels
  let z : L.P → ℂ := fun p => (Y (j p)).sum
  have hz (R : ↥C.matching) : D.aggregate R.val (C.I R.val) = z (L.star R) := by
    obtain ⟨t⟩ := L.transport R _ (hj (L.star R)).symm
    exact transport_sum t
  have hz' (k : M) : (Y k).sum = z (L.inner k) := by
    obtain ⟨R, hR⟩ := hs (L.inner k)
    obtain ⟨t⟩ := L.transport R k hR
    rw [← transport_sum t, hz, hR]
  have hw := ((leviRearrangement.2.2 L.star L.inner).2 L.X L.Z L.starLabels
    L.innerLabels L.relative z (Set.toFinite _)).2.2
  rw [restrict_I hv]
  exact (finsum_congr fun R => congrArg₂ (· * ·) (L.starRatio R) (hz R)).trans
    (hw.trans (finsum_congr fun k => congrArg₂ (· * ·) (L.innerRatio k) (hz' k)).symm)

private theorem split_B (hl : C.LocalFormula)
    (hi : ∀ R d, (Function.support fun i => D.coeff R d i * C.I R d i).Finite)
    (hs : G.toMultipleGroup.IsQuasiSplit →
      ∀ R d, (Function.support fun i => D.coeff R d i * C.S R d i).Finite) :
    (∑ᶠ R, D.ratio R * D.aggregate R (D.B R)) =
      (∑ᶠ R, D.ratio R * D.aggregate R (C.I R)) -
        if G.toMultipleGroup.IsQuasiSplit then ∑ᶠ R, D.ratio R * D.aggregate R (C.S R) else 0 := by
  by_cases hq : G.toMultipleGroup.IsQuasiSplit
  · let := D.finiteStar
    rw [ite_eq_left hq, ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
    apply finsum_congr
    intro R
    let := D.finiteDatum R
    rw [← mul_sub]
    congr 1
    unfold LeviExtensionSum.aggregate
    rw [← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
    apply finsum_congr
    intro d
    rw [← mul_sub, ← finsum_sub_distrib (hi R d) (hs hq R d)]
    congr 1
    apply finsum_congr
    intro i
    rw [hl, ite_eq_left hq, mul_sub]
  · unfold LocalFormula at hl
    simp [LeviExtensionSum.aggregate, hl, hq]

end LeviCorrespondence

open LeviCorrespondence

theorem leviCorrespondence : LeviCorrespondenceStatement.{u,e,v,w,r,m,s} := by
  intro F _ _ G E D C M a Y hl hv hc hy hb
  obtain ⟨L⟩ := hc
  have hi := supported_I L hv hy
  have hs := supported_S hl hi hb
  exact ⟨hi, hs, by rw [split_B hl hi hs, compare_I L hv]⟩

end Langlands.Stabilization.Geometric
