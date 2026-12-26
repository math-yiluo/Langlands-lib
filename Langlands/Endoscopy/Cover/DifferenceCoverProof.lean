import Langlands.Endoscopy.Cover.DifferenceCover

/-! # Comparing the geometric character with the product over Galois orbits -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u
namespace DifferenceCover

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {R S : Finset (splitCharacters F K T)}
    {D : CoverDatum F K T ↥S} (hd : ∀ a, D.label a = a.val)
    {δ : Lie.AffinePoints T.toGrp F} {x : splitCharacters F K T → Kˣ}
    {χ : splitCharacters F K T → Kˣ → ℂˣ}

local notation "ρ" => characterLattice.galoisRepresentation F K T
local notation "q" => Quotient.mk (orbitSetoid ρ)

section
include hd

private theorem act_val (s : K ≃ₐ[F] K) (a : ↥S) : (D.act s a).val = ρ s a.val := by
  rw [← hd, D.galois, hd]

private theorem neg_val (a : ↥S) : (D.neg a).val = -a.val := by
  rw [← hd, D.negative, hd]

private theorem act_eq (s : K ≃ₐ[F] K) (a b : ↥S) : D.act s a = b ↔ ρ s a.val = b.val := by
  rw [← act_val hd, Subtype.ext_iff]

private theorem symmetric (a : ↥S) : D.Symmetric a ↔ IsSymmetric ρ a.val := by
  simp only [AdmissibleSet.Symmetric, IsSymmetric, act_eq hd, neg_val hd]

private theorem units (a : ↥S) : D.fieldUnits a = rootFieldUnits ρ a.val := by
  ext z
  change (∀ s : K ≃ₐ[F] K, D.act s a = a → s (z : K) = z) ↔
    (∀ s : K ≃ₐ[F] K, ρ s a.val = a.val → s (z : K) = z)
  simp only [act_eq hd]

private theorem pair_units (a : ↥S) : D.pairUnits a = pmRootFieldUnits ρ a.val := by
  ext z
  change (∀ s : K ≃ₐ[F] K, D.act s a = a ∨ D.act s a = D.neg a → s (z : K) = z) ↔
    (∀ s : K ≃ₐ[F] K, ρ s a.val = a.val ∨ ρ s a.val = -a.val → s (z : K) = z)
  simp only [act_eq hd, neg_val hd]

private theorem norm (a : ↥S) (z : Kˣ) : D.IsNorm a z ↔ IsRootNorm ρ a.val z := by
  simp only [CoverDatum.IsNorm, IsRootNorm, units hd, act_eq hd, neg_val hd]

theorem restrict (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ) : D.IsChi (χ ∘ Subtype.val) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    rw [units hd]
    exact hχ.map_mul a.val (hs a.property)
  · intro s a
    simp only [Function.comp_apply, units hd, act_val hd]
    exact hχ.galois s a.val (hs a.property)
  · intro a
    simp only [Function.comp_apply, units hd, neg_val hd]
    exact hχ.neg a.val (hs a.property)
  · intro a ha
    simp only [Function.comp_apply, pair_units hd, norm hd]
    exact hχ.quadratic a.val (hs a.property) ((symmetric hd a).mp ha)

theorem restrict_continuous [TopologicalSpace K] (hs : S ⊆ R)
    (hχ : IsContinuousChiDatum ρ R χ) : D.IsContinuous (χ ∘ Subtype.val) := by
  intro a
  rw [units hd]
  exact hχ a.val (hs a.property)

private theorem ratio (hx : IsRootTuple ρ S (pointValues F K T δ) x) (a : ↥S) :
    D.value a δ = x a.val / x (-a.val) := by
  change pointValues F K T δ (.ofAdd (D.label a)) = _
  rw [hd]
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  exact (hx.ratio a.val a.property).symm

private theorem opposite_mem (hx : IsRootTuple ρ S (pointValues F K T δ) x) (a : ↥S) :
    x (-a.val) ∈ rootFieldUnits ρ a.val := by
  have hn : -a.val ∈ S := neg_val hd a ▸ (D.neg a).property
  intro s hs
  rw [← hx.galois s _ hn, map_neg, hs]

end

private theorem tuple_mem (hx : IsRootTuple ρ S (pointValues F K T δ) x)
    {α : splitCharacters F K T} (h : α ∈ S) : x α ∈ rootFieldUnits ρ α := by
  intro s hs
  rw [← hx.galois s _ h, hs]

include hd in
theorem lift (hx : IsRootTuple ρ S (pointValues F K T δ) x) :
    ∃! p, D.IsTupleLift δ x p := by
  let y : D.Orbit → Kˣ := fun O => if D.Symmetric O.out then x O.out.val else D.value O.out δ
  have hy : (δ, y) ∈ D.lifts := by
    intro O
    change y O ∈ D.fieldUnits O.out ∧ D.orbitMap O.out (y O) = D.value O.out δ
    rw [units hd]
    by_cases h : D.Symmetric O.out
    · simp only [y, ite_eq_left h, CoverDatum.orbitMap, dite_eq_left h]
      refine ⟨tuple_mem hx O.out.property, ?_⟩
      have he := (act_eq hd _ _ _).mp h.choose_spec
      rw [neg_val hd] at he
      have hu : x (-O.out.val) = Units.map (h.choose : K →* K) (x O.out.val) := by
        rw [← he]
        exact Units.ext (hx.galois h.choose _ O.out.property)
      rw [ratio hd hx, hu]
      rfl
    · simp only [y, ite_eq_right h, CoverDatum.orbitMap, dite_eq_right h]
      refine ⟨?_, rfl⟩
      rw [ratio hd hx]
      exact (rootFieldUnits ρ O.out.val).div_mem (tuple_mem hx O.out.property) (opposite_mem hd hx _)
  refine ⟨⟨(δ, y), hy⟩, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro p hp
  exact Subtype.ext (Prod.ext hp.1 (funext hp.2))

/-- Ordinary Galois orbits contained in one signed orbit. -/
private def parts (O : D.Orbit) : Finset (Quotient (orbitSetoid ρ)) :=
  {q O.out.val, q (-O.out.val)}

section
include hd

private theorem mem_parts (a : ↥S) (O : D.Orbit) :
    q a.val ∈ parts O ↔ Quotient.mk D.signedRel a = O := by
  rw [parts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · obtain ⟨s, hs⟩ := Quotient.exact h.symm
      exact Eq.trans (Quotient.sound ⟨s, Or.inl ((act_eq hd _ _ _).mpr hs)⟩) O.out_eq
    · obtain ⟨s, hs⟩ := Quotient.exact h.symm
      refine Eq.trans (Quotient.sound ⟨s, Or.inr ?_⟩) O.out_eq
      rwa [act_eq hd, neg_val hd]
  · intro h
    obtain ⟨s, hs | hs⟩ := Quotient.exact (h.trans O.out_eq.symm)
    · exact Or.inl (Eq.symm (Quotient.sound ⟨s, (act_eq hd _ _ _).mp hs⟩))
    · rw [act_eq hd, neg_val hd] at hs
      exact Or.inr (Eq.symm (Quotient.sound ⟨s, hs⟩))

private theorem part_subset (O : D.Orbit) : parts O ⊆ orbits ρ S := by
  intro z hz
  rw [parts, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Finset.mem_image.mpr ⟨_, O.out.property, rfl⟩
  · exact Finset.mem_image.mpr ⟨_, (D.neg O.out).property, by rw [neg_val hd]⟩

private theorem disjoint : Set.PairwiseDisjoint (D.orbitFinset : Set D.Orbit) (parts (D := D)) := by
  intro O _ P _ hne
  apply Finset.disjoint_left.mpr
  intro z ho hp
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (part_subset hd _ ho)
  exact hne (((mem_parts hd ⟨α, hα⟩ O).mp ho).symm.trans ((mem_parts hd ⟨α, hα⟩ P).mp hp))

private theorem decompose : orbits ρ S = D.orbitFinset.biUnion parts := by
  ext z
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp h
    let a : ↥S := ⟨α, hα⟩
    exact ⟨Quotient.mk D.signedRel a, by simp [CoverDatum.orbitFinset],
      (mem_parts hd a _).mpr rfl⟩
  · rintro ⟨O, _, h⟩
    exact part_subset hd O h

end

private theorem eval_out (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ)
    (hx : IsRootTuple ρ S (pointValues F K T δ) x) {α : splitCharacters F K T} (ha : α ∈ S) :
    χ (q α).out (x (q α).out) = χ α (x α) := by
  obtain ⟨s, he⟩ := Quotient.exact (q α).out_eq
  have hu : x (ρ s α) = Units.map (s : K →* K) (x α) := Units.ext (hx.galois s α ha)
  rw [← he, hu, hχ.galois s α (hs ha) _ (tuple_mem hx ha)]

section
include hd

private theorem asymmetric (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ)
    (hx : IsRootTuple ρ S (pointValues F K T δ) x) (a : ↥S) :
    χ a.val (D.value a δ) = χ a.val (x a.val) * χ (-a.val) (x (-a.val)) := by
  have hz := opposite_mem hd hx a
  have ha := hs a.property
  have hmul := hχ.map_mul a.val ha
  have hi := (rootFieldUnits ρ a.val).inv_mem hz
  have hone : χ a.val 1 = 1 := by
    have h := hmul _ hz _ (rootFieldUnits ρ a.val).one_mem
    rw [mul_one] at h
    exact mul_left_cancel (show χ a.val (x (-a.val)) * χ a.val 1 = χ a.val (x (-a.val)) * 1 by
      rw [← h, mul_one])
  rw [ratio hd hx, div_eq_mul_inv, hmul _ (tuple_mem hx a.property) _ hi, hχ.neg _ ha _ hz]
  congr 1
  rw [eq_inv_iff_mul_eq_one, ← hmul _ hi _ hz, inv_mul_cancel, hone]

/-- A signed orbit accounts for one or two Galois orbits according to symmetry. -/
theorem product (hs : S ⊆ R) (hχ : IsChiDatum ρ R χ)
    (hx : IsRootTuple ρ S (pointValues F K T δ) x) {p : D.lifts} (hp : D.IsTupleLift δ x p) :
    D.orbitProduct (χ ∘ Subtype.val) p = tupleChi ρ S χ x := by
  unfold CoverDatum.orbitProduct tupleChi
  rw [decompose hd, Finset.prod_biUnion (disjoint hd)]
  refine Finset.prod_congr rfl ?_
  intro O _
  rw [Function.comp_apply, hp.2 O, parts]
  have he : q (-O.out.val) = q O.out.val ↔ D.Symmetric O.out := by
    rw [symmetric hd]
    exact ⟨Quotient.exact, fun h => Quotient.sound (s := orbitSetoid ρ) h⟩
  by_cases h : D.Symmetric O.out
  · rw [ite_eq_left h, he.mpr h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.prod_singleton, eval_out hs hχ hx O.out.property]
  · have hn : -O.out.val ∈ S := neg_val hd O.out ▸ (D.neg O.out).property
    have hne : q O.out.val ∉ ({q (-O.out.val)} : Finset _) := fun hh =>
      h (he.mp (Finset.mem_singleton.mp hh).symm)
    rw [ite_eq_right h, Finset.prod_insert hne, Finset.prod_singleton,
      eval_out hs hχ hx O.out.property, eval_out hs hχ hx hn]
    exact asymmetric hd hs hχ hx O.out

end

private theorem stable {RH : Finset (splitCharacters F K T)} (hR : IsGaloisRootSet ρ R)
    (hg : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ RH, ρ σ α ∈ RH)
    (hn : ∀ α ∈ RH, -α ∈ RH) : IsGaloisRootSet ρ (R \ RH) := by
  refine ⟨?_, ?_, fun h => hR.zero_not_mem (Finset.sdiff_subset h)⟩
  · intro σ α h
    obtain ⟨hr, hm⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hR.galois_mem σ _ hr, fun h' =>
      hm (by simpa only [Representation.inv_self_apply] using hg σ⁻¹ _ h')⟩
  · intro α h
    obtain ⟨hr, hm⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hR.neg_mem _ hr, fun h' => hm (by simpa using hn _ h')⟩

end DifferenceCover

theorem differenceCover : DifferenceCoverStatement := by
  intro hroots F K _ _ _ _ _ G H _ _ T U i j f hG hH hi hj hT hU ρ R S
  have hfin := roots_baseChange_finite hG i hT
  have hS : IsGaloisRootSet ρ S :=
    DifferenceCover.stable (rootFinset_isGaloisRootSet hG hi hT)
      (fun σ _ h => rootFinsetFrom_galois hfin σ h)
      (fun _ h => rootFinsetFrom_neg hfin (fun _ => neg_mem_roots_baseChange hG hi hT)
        (fun _ => neg_mem_roots_baseChange hH hj hU) h)
  refine ⟨hS, ?_⟩
  intro D χ hχ
  have hd : ∀ a, D.label a = a.val := fun _ => rfl
  have hs : S ⊆ R := Finset.sdiff_subset
  have hc := DifferenceCover.restrict hd hs hχ
  have ht := DifferenceCover.restrict_continuous hd hs (χ := χ)
  refine ⟨hc, ht, fun h h' => h.1 _ hc (ht h'), ?_⟩
  intro γH a δ γT ha hr
  have h := hroots F K G H T U i j f hG hH hi hj hT hU γH a χ ha hχ hr
  refine ⟨h.1, ?_⟩
  intro x hx
  refine ⟨DifferenceCover.lift hd hx, ?_⟩
  intro p hp
  have he := DifferenceCover.product hd hs hχ hx hp
  refine ⟨hp.1, he, ?_⟩
  intro θ hθ
  have hval (e : rootsOfUnity 2 ℂ) : θ.val (D.toCover (e, p)) = (e : ℂˣ) * tupleChi ρ S χ x := by
    rw [hθ (e, p), ← he]
  refine ⟨hval, ?_⟩
  intro hdiff
  rw [h.2.2.1 x hx hdiff, hval, OneMemClass.coe_one, one_mul]

end Langlands.Endoscopy.Cover
