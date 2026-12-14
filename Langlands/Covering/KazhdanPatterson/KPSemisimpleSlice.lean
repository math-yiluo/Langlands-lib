import Langlands.HarmonicAnalysis.UnitConjugation.LieSemisimpleSliceNeighborhood
import Mathlib.LinearAlgebra.JordanChevalley

/-! # Clopen conjugation slices for a prescribed semisimple element

The construction adapts `exists_lieSemisimpleSliceNeighborhood_mem` to a specified
centralizer. Jordan–Chevalley uniqueness identifies the selected root at the base
point. No decrease of dimension is required, so central elements are allowed.
-/

noncomputable section
namespace Langlands.KazhdanPatterson

open HarmonicAnalysis.UnitConjugation _root_.Algebra
open Function Module Set _root_.Polynomial
open HarmonicAnalysis.ConjugationDomain

universe u v

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}
local notation "W(" F "," S ")" => LinearMap.range (adjointEndomorphism F S)

section Algebra

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

private theorem commute_of_commute_aeval {a x : A} (h : Commute a x) (q : F[X]) :
    Commute a (aeval x q) := by
  apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) _ h
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨q, rfl⟩

private theorem mem_centralizer_of_commute {x s : A} (h : Commute s x) : x ∈ C(F, s) :=
  (Subalgebra.mem_centralizer_iff F).2 fun _t ht => (Set.mem_singleton_iff.mp ht).symm ▸ h.eq

private theorem commute_of_mem_centralizer {x s : A} (h : x ∈ C(F, s)) : Commute s x :=
  (Subalgebra.mem_centralizer_iff F).1 h s (Set.mem_singleton _)

private theorem injective_sliceIntertwiner_of_polynomial {s : A}
    (h : IsCompl (C(F, s)).toSubmodule (W(F, s))) (x : C(F, s)) (q : F[X])
    (hq : aeval x.val q = s) : Injective (sliceIntertwiner x x) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hcomm : Commute x.val (w : A) := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hw))
  have hs : Commute (w : A) s :=
    (congrArg (Commute (w : A)) hq).mp (commute_of_commute_aeval hcomm.symm q)
  exact Subtype.ext (Submodule.disjoint_def.mp h.disjoint _
    (mem_centralizer_of_commute (F := F) hs.symm) w.property)

end Algebra

section Topology

variable {F : Type u} [NontriviallyNormedField F] {A : Type v}
  [NormedRing A] [NormedAlgebra F A]

private def unitConjugationAlgHom (g : Aˣ) : A →ₐ[F] A where
  toFun := conjugationHomeomorph g
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' t := by
    change (g : A) * algebraMap F A t * (g⁻¹ : Aˣ).val = algebraMap F A t
    rw [← Algebra.commutes t (g : A), mul_assoc, g.mul_inv, mul_one]

private theorem continuousOn_aeval_coefficientRootPolynomial {n : ℕ} {D : Set A}
    {c : A → Fin n → F} (hc : ContinuousOn c D) :
    ContinuousOn (fun X => aeval X (coefficientRootPolynomial (c X))) D := by
  simp only [coefficientRootPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X,
    ← Algebra.smul_def]
  exact continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hc).smul (continuousOn_id.pow _)

private theorem isClopen_val_image {T : Type*} [TopologicalSpace T] {D : Set T} {V : Set D}
    (hD : IsClopen D) (hV : IsClopen V) : IsClopen (Subtype.val '' V) :=
  ⟨hD.1.isClosedMap_subtype_val _ hV.1, hD.2.isOpenMap_subtype_val _ hV.2⟩

end Topology

/-- The clopen slice conditions at a prescribed center. -/
structure KPSemisimpleSlice {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] (S : A) [IsTopologicalRing (C(F, S))]
    (U : Set (C(F, S))) : Prop where
  clopen : IsClopen U
  saturation : IsClopen (conjugationSaturation (Subtype.val '' U : Set A))
  center : (⟨S, mem_centralizer_of_commute (Commute.refl S)⟩ : C(F, S)) ∈ U
  openMap : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val)
  invariant : ∀ g : (C(F, S))ˣ, ∀ X ∈ U, conjugationHomeomorph g X ∈ U
  injective : ∀ X ∈ U, Injective (sliceIntertwiner X X)
  transport : ∀ (g : Aˣ) (X Y : C(F, S)), X ∈ U → Y ∈ U →
    conjugationHomeomorph g X.val = Y.val → (g : A) ∈ C(F, S)

/-- The selector takes a semisimple base point to itself. -/
private theorem selector_eq_self {F : Type u} [Field F] [PerfectField F] {A : Type v}
    [Ring A] [Algebra F A] [FiniteDimensional F A] {S T : A}
    (hs : (_root_.Algebra.lmul F A S).IsSemisimple)
    (ht : (_root_.Algebra.lmul F A T).IsSemisimple) (hn : IsNilpotent (S - T))
    {q : F[X]} (he : aeval S q = T) : T = S := by
  let L := _root_.Algebra.lmul F A
  have hc : Commute S T := he ▸ commute_of_commute_aeval (Commute.refl S) q
  have hN : IsNilpotent (L (S - T)) := hn.map L
  have hC : Commute (L (S - T)) (L T) := (hc.sub_left (Commute.refl T)).map L
  apply _root_.Algebra.lmul_injective (R := F)
  exact (Module.End.isNilpotent_isSemisimple_unique hN ht (IsNilpotent.zero) hs hC
    (Commute.zero_left _) (by rw [map_sub, sub_add_cancel, zero_add])).2

theorem kpSemisimpleSlice_exists (F : Type u) [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [PerfectField F] {A : Type v} [NormedRing A] [NormedAlgebra F A]
    [FiniteDimensional F A] [Nontrivial A] (S : A)
    (hSS : (_root_.Algebra.lmul F A S).IsSemisimple) :
    ∃ U : Set (C(F, S)), KPSemisimpleSlice S U := by
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : CompleteSpace A := FiniteDimensional.complete F A
  obtain ⟨p, hp, T, ht, hN, V, c, hV, hb₀, hc, he₀, hroot⟩ :=
    semisimplePolynomialSelector F A (finrank_pos) S
  obtain rfl := (selector_eq_self hSS ht hN he₀).symm
  let B := C(F, S)
  let s : B := ⟨S, mem_centralizer_of_commute (Commute.refl S)⟩
  let : CompleteSpace B := FiniteDimensional.complete F B
  let char : A → Fin (finrank F A) → F := charpolyCoefficients F
  have hchar : Continuous char := continuous_charpolyCoefficients
  let D : Set A := char ⁻¹' V
  have hD : IsClopen D := hV.preimage hchar
  let r (X : A) : A := aeval X (coefficientRootPolynomial (c (char X)))
  have hr : ContinuousOn r D :=
    continuousOn_aeval_coefficientRootPolynomial (hc.comp hchar.continuousOn fun _ h => h)
  have hrconj (g : Aˣ) (X : A) : r (conjugationHomeomorph g X) = conjugationHomeomorph g (r X) := by
    change aeval (conjugationHomeomorph g X) (coefficientRootPolynomial
      (c (charpolyCoefficients F (conjugationHomeomorph g X)))) = conjugationHomeomorph g (r X)
    rw [charpolyCoefficients_conjugation]
    exact aeval_algHom_apply (unitConjugationAlgHom (F := F) g) X _
  have hDconj (g : Aˣ) (X : A) (hX : X ∈ D) : conjugationHomeomorph g X ∈ D := by
    change charpolyCoefficients F (conjugationHomeomorph g X) ∈ V
    rwa [charpolyCoefficients_conjugation]
  have hrS : aeval S p = 0 := by
    rw [← he₀]
    exact hroot S hb₀
  let rootMap : D → {x : A | aeval x p = 0} := fun x => ⟨r x.val, hroot x.val x.property⟩
  have hrootMap : Continuous rootMap := hr.domRestrict.subtype_mk _
  let O := conjugationSaturation ({S} : Set A)
  let Ω : Set A := Subtype.val '' (rootMap ⁻¹' ((Subtype.val : {x : A | aeval x p = 0} → A) ⁻¹' O))
  have hΩ : IsClopen Ω := isClopen_val_image hD
    ((separableRootOrbitClopen F A Units.isOpen p hp S hrS).preimage hrootMap)
  have hΩmem (X : A) : X ∈ Ω ↔ X ∈ D ∧ r X ∈ O := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hX, hx⟩
      exact ⟨⟨X, hX⟩, hx, rfl⟩
  let D' : Set B := (Subtype.val : B → A) ⁻¹' D
  have hD' : IsClopen D' := hD.preimage continuous_subtype_val
  let r' (X : B) : B := aeval X (coefficientRootPolynomial (c (char X.val)))
  have hr' : ContinuousOn r' D' := continuousOn_aeval_coefficientRootPolynomial
    ((hc.comp hchar.continuousOn fun _ h => h).comp continuous_subtype_val.continuousOn fun _ h => h)
  have hr'val (X : B) : (r' X).val = r X.val :=
    (aeval_algHom_apply B.val X _).symm
  have hr'root (X : D') : aeval (r' X.val) p = 0 := by
    apply Subtype.coe_injective
    change B.val (aeval (r' X.val) p) = B.val 0
    rw [← aeval_algHom_apply, map_zero]
    change aeval (r' X.val).val p = 0
    rw [hr'val]
    exact hroot X.val.val X.property
  have hrs : aeval s p = 0 := by
    apply Subtype.coe_injective
    change B.val (aeval s p) = B.val 0
    rw [← aeval_algHom_apply, map_zero]
    exact hrS
  let rootMap' : D' → {x : B | aeval x p = 0} := fun x => ⟨r' x.val, hr'root x⟩
  have hrootMap' : Continuous rootMap' := hr'.domRestrict.subtype_mk _
  have hsconj (g : Bˣ) : conjugationHomeomorph g s = s := by
    apply Subtype.ext
    change (g.val : A) * S * ((g⁻¹ : Bˣ).val : A) = S
    rw [← (commute_of_mem_centralizer g.val.property).eq, mul_assoc]
    exact congrArg (S * ·) (congrArg Subtype.val g.mul_inv) |>.trans (mul_one S)
  have hO' : conjugationSaturation ({s} : Set B) = {s} := by
    apply le_antisymm ?_ (subset_conjugationSaturation _)
    intro Y hY
    obtain ⟨g, x, hx, hEq⟩ := mem_conjugationSaturation_iff.mp hY
    rw [mem_singleton_iff.mp hx] at hEq
    exact mem_singleton_iff.mpr (hEq.symm.trans (hsconj g))
  let U : Set B := Subtype.val '' (rootMap' ⁻¹' ((Subtype.val : {x : B | aeval x p = 0} → B) ⁻¹' {s}))
  have hU : IsClopen U := by
    apply isClopen_val_image hD'
    rw [← hO']
    exact (separableRootOrbitClopen F B Units.isOpen p hp s hrs).preimage hrootMap'
  have hUmem (X : B) : X ∈ U ↔ X.val ∈ D ∧ r X.val = S := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hEq : r' x.val = s := hx
      exact ⟨x.property, (hr'val x.val).symm.trans (congrArg Subtype.val hEq)⟩
    · rintro ⟨hX, hEq⟩
      refine ⟨⟨X, hX⟩, ?_, rfl⟩
      exact Subtype.ext ((hr'val X).trans hEq)
  have hΩeq : conjugationSaturation (Subtype.val '' U : Set A) = Ω := by
    ext X
    rw [hΩmem]
    constructor
    · rintro hX
      obtain ⟨g, _, ⟨Y, hY, rfl⟩, rfl⟩ := mem_conjugationSaturation_iff.mp hX
      obtain ⟨hYD, hYr⟩ := (hUmem Y).mp hY
      change conjugationHomeomorph g Y.val ∈ D ∧ r (conjugationHomeomorph g Y.val) ∈ O
      refine ⟨hDconj g _ hYD, ?_⟩
      rw [hrconj, hYr]
      exact conjugationHomeomorph_mem_conjugationSaturation g (mem_singleton S)
    · rintro ⟨hX, hrX⟩
      obtain ⟨g, t, ht, he⟩ := mem_conjugationSaturation_iff.mp hrX
      have hsX : conjugationHomeomorph g S = r X := mem_singleton_iff.mp ht ▸ he
      let Y := conjugationHomeomorph g⁻¹ X
      have hYr : r Y = S := by
        rw [show r Y = conjugationHomeomorph g⁻¹ (r X) from hrconj g⁻¹ X, ← hsX,
          ← conjugationHomeomorph_symm, Homeomorph.symm_apply_apply]
      have hYcomm : Commute S Y := hYr ▸ (commute_of_commute_aeval (Commute.refl Y) _).symm
      let Y' : B := ⟨Y, mem_centralizer_of_commute hYcomm⟩
      have hY'U : Y' ∈ U := (hUmem Y').mpr ⟨hDconj g⁻¹ X hX, hYr⟩
      exact mem_conjugationSaturation_iff.mpr ⟨g, Y, ⟨Y', hY'U, rfl⟩, by
        change conjugationHomeomorph g Y = X
        rw [show Y = (conjugationHomeomorph g).symm X from (conjugationHomeomorph_symm g X).symm,
          Homeomorph.apply_symm_apply]⟩
  have hCompl := isCompl_centralizer_range_adjoint hSS
  have hInj (X : B) (hX : X ∈ U) : Injective (sliceIntertwiner X X) :=
    injective_sliceIntertwiner_of_polynomial hCompl X _ ((hUmem X).mp hX).2
  refine ⟨U, hU, hΩeq.symm ▸ hΩ, (hUmem s).mpr ⟨hb₀, he₀⟩,
    lieConjugationSliceSubmersion F A B U hU.2 fun X hX =>
      sup_range_eq_top_of_sliceIntertwiner hCompl X (hInj X hX), ?_, hInj, ?_⟩
  · intro g X hX
    let G := Units.map B.val.toMonoidHom g
    have he : (conjugationHomeomorph g X).val = conjugationHomeomorph G X.val := rfl
    apply (hUmem _).mpr
    rw [he, hrconj, ((hUmem X).mp hX).2]
    exact ⟨hDconj G _ ((hUmem X).mp hX).1, congrArg Subtype.val (hsconj g)⟩
  · intro g X Y hX hY hXY
    have hsG : conjugationHomeomorph g S = S := by
      calc
        _ = conjugationHomeomorph g (r X.val) := congrArg _ ((hUmem X).mp hX).2.symm
        _ = r (conjugationHomeomorph g X.val) := (hrconj g X.val).symm
        _ = S := (congrArg r hXY).trans ((hUmem Y).mp hY).2
    apply mem_centralizer_of_commute
    exact (g.mul_inv_eq_iff_eq_mul.mp hsG).symm

end Langlands.KazhdanPatterson
