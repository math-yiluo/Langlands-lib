import Langlands.GroupScheme.Loop.SequenceLaurent

/-! # Reassembly of bounded Laurent sequences -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.IndSchemePresentation Langlands.GroupScheme.CharacterAction

namespace Langlands.GroupScheme.Loop
namespace SequenceLaurent

variable (K : Type u) [Field K]

private theorem injective : Function.Injective (laurentEvaluation K) := by
  intro x y h
  apply HahnSeries.ext
  funext n i
  exact congrArg (fun z : LaurentSeries K => z.coeff n) (congrFun h i)

private theorem range_eq : (laurentEvaluation K).range =
    boundedSequences (Valued.v (R := LaurentSeries K)).valuationSubring := by
  let v := Valued.v (R := LaurentSeries K)
  let O := v.valuationSubring
  have hv := Valuation.isEquiv_valuation_valuationSubring v
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨O.valuation (HahnSeries.single x.order (1 : K)), fun i => ?_⟩
    apply (hv _ _).mp
    unfold v
    rw [LaurentSeries.valuation_single_zpow, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    exact congrFun (HahnSeries.coeff_eq_zero_of_lt_order hn) i
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := O.valuation_surjective b
    let D := max (v a) 1
    have hD : D ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right (v a) 1)).ne'
    have h : BddBelow (Function.support (fun n i => (f i).coeff n)) := by
      refine ⟨-WithZero.log D, fun n hn => le_of_not_gt fun hlt => hn ?_⟩
      funext i
      apply (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hD).mp _ n hlt
      exact ((hv _ _).mpr ((hb i).trans_eq ha.symm)).trans (le_max_left _ _)
    refine ⟨HahnSeries.mk (fun n i => (f i).coeff n) (Set.IsWF.isPWO h.wellFoundedOn_lt), ?_⟩
    funext i
    exact HahnSeries.ext rfl

private noncomputable abbrev proj (i : ℕ) : CommRingCat.of (LaurentSeries (ℕ → K)) ⟶
    CommRingCat.of (LaurentSeries K) :=
  CommRingCat.ofHom (laurentMap (k := CommRingCat.of K) (sequenceEval K i))

private theorem coord_ext {Y : Scheme.{u}} [IsAffine Y]
    (f g : Spec (CommRingCat.of (LaurentSeries (ℕ → K))) ⟶ Y)
    (h : ∀ i, Spec.map (proj K i) ≫ f = Spec.map (proj K i) ≫ g) : f = g := by
  rw [← cancel_mono Y.isoSpec.hom]
  suffices Spec.preimage (f ≫ Y.isoSpec.hom) = Spec.preimage (g ≫ Y.isoSpec.hom) by
    simpa only [Spec.map_preimage] using congrArg Spec.map this
  ext z : 2
  apply injective K
  funext i
  have e : Spec.preimage (f ≫ Y.isoSpec.hom) ≫ proj K i =
      Spec.preimage (g ≫ Y.isoSpec.hom) ≫ proj K i := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      ← Category.assoc, h, Category.assoc]
  exact congr($(e).hom z)

private theorem assemble_iff {Y : Scheme.{u}} [IsAffine Y]
    (x : ℕ → (Spec (CommRingCat.of (LaurentSeries K)) ⟶ Y)) :
    (∃ p : Spec (CommRingCat.of (LaurentSeries (ℕ → K))) ⟶ Y,
      ∀ i, Spec.map (proj K i) ≫ p = x i) ↔
    ∀ z : Γ(Y, ⊤), (fun i => (Spec.preimage (x i ≫ Y.isoSpec.hom)).hom z) ∈
      boundedSequences (Valued.v (R := LaurentSeries K)).valuationSubring := by
  rw [← range_eq K]
  constructor
  · rintro ⟨p, hp⟩ z
    refine ⟨(Spec.preimage (p ≫ Y.isoSpec.hom)).hom z, ?_⟩
    funext i
    have e : Spec.preimage (p ≫ Y.isoSpec.hom) ≫ proj K i =
        Spec.preimage (x i ≫ Y.isoSpec.hom) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, hp]
    exact congr($(e).hom z)
  · intro h
    let e := RingEquiv.ofBijective (laurentEvaluation K).rangeRestrict
      ⟨fun _ _ he => injective K (congrArg Subtype.val he), RingHom.rangeRestrict_surjective _⟩
    let f := RingHom.pi (f := fun _ : ℕ => LaurentSeries K)
      fun i => (Spec.preimage (x i ≫ Y.isoSpec.hom)).hom
    let g := RingHom.codRestrict f (laurentEvaluation K).range h
    let a := CommRingCat.ofHom (e.symm.toRingHom.comp g)
    refine ⟨Spec.map a ≫ Y.isoSpec.inv, fun i => ?_⟩
    have ha : a ≫ proj K i = Spec.preimage (x i ≫ Y.isoSpec.hom) := by
      ext z : 2
      exact congrFun (congrArg Subtype.val (e.apply_symm_apply (g z))) i
    rw [← Category.assoc, ← Spec.map_comp, ha, Spec.map_preimage, Category.assoc,
      Y.isoSpec.hom_inv_id, Category.comp_id]

end SequenceLaurent

open SequenceLaurent in
theorem sequenceLaurent : SequenceLaurentStatement.{u} := by
  intro K hK O A R
  refine ⟨injective K, range_eq K, ?_⟩
  intro V hV x
  refine Iff.trans ?_ (assemble_iff K (fun i => (x i).left))
  constructor
  · rintro ⟨p, hp, -⟩
    exact ⟨p.left, fun i => congr($(hp i).left)⟩
  · rintro ⟨p, hp⟩
    have hw : p ≫ V.hom = (puncturedSpec (k := CommRingCat.of K) R).hom := by
      apply coord_ext K
      intro i
      rw [← Category.assoc, hp]
      exact (Over.w (x i)).trans
        (Over.w (puncturedSpecMap (k := CommRingCat.of K) (sequenceEval K i))).symm
    refine ⟨Over.homMk p hw, fun i => Over.OverMorphism.ext (hp i), ?_⟩
    intro q hq
    apply Over.OverMorphism.ext
    apply coord_ext K
    intro i
    exact Eq.trans (congr($(hq i).left)) (hp i).symm

end Langlands.GroupScheme.Loop
