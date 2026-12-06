import Langlands.HarmonicAnalysis.UnitConjugation.LieConjugationSliceSubmersion
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleSliceIntertwiner

/-! # Clopen semisimple slices for Lie algebra conjugation -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Module Set _root_.Polynomial
open ConjugationDomain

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

theorem sup_range_eq_top_of_sliceIntertwiner [FiniteDimensional F A] {s : A}
    (h : IsCompl (C(F, s)).toSubmodule (W(F, s))) (x : C(F, s))
    (hx : Injective (sliceIntertwiner x x)) :
    (C(F, s)).toSubmodule ⊔ (adjointEndomorphism F x.val).range = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro a
  obtain ⟨⟨b, w⟩, hbw⟩ := ((C(F, s)).toSubmodule.prodEquivOfIsCompl (W(F, s)) h).surjective a
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hx w
  exact Submodule.mem_sup.mpr ⟨b.val, b.property, w.val,
    ⟨z.val, congrArg Subtype.val hz⟩, hbw⟩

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

/-- Away from central nilpotent translates, every element belongs to a clopen saturation of a
clopen slice in a smaller semisimple centralizer. Conjugation is open on the slice, and every
ambient unit transporting two slice points belongs to the centralizer. -/
def LieSemisimpleSliceNeighborhoodStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [PerfectField F]
    (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    ∀ X₀ : A, (∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent (X₀ - Z)) →
    ∃ S : A, (Algebra.lmul F A S).IsSemisimple ∧ IsSemisimpleRing (C(F, S)) ∧
      finrank F (C(F, S)) < finrank F A ∧
    ∃ U : Set (C(F, S)), U.Nonempty ∧ IsClopen U ∧
      IsClopen (conjugationSaturation (Subtype.val '' U : Set A)) ∧
      X₀ ∈ conjugationSaturation (Subtype.val '' U : Set A) ∧
      IsOpenMap (lieConjugationOnSlice (C(F, S)) U) ∧
      (∀ g : (C(F, S))ˣ, ∀ X ∈ U, conjugationHomeomorph g X ∈ U) ∧
      (∀ X ∈ U, Injective (sliceIntertwiner X X)) ∧
      ∀ (g : Aˣ) (X Y : C(F, S)), X ∈ U → Y ∈ U →
        conjugationHomeomorph g X.val = Y.val → (g : A) ∈ C(F, S)

/-- The smaller centralizer slice may be chosen to contain the given point. -/
theorem exists_lieSemisimpleSliceNeighborhood_mem
    (F : Type u) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [PerfectField F]
    (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    (X₀ : A) (h₀ : ∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent (X₀ - Z)) :
    ∃ S : A, (Algebra.lmul F A S).IsSemisimple ∧ IsSemisimpleRing (C(F, S)) ∧
      finrank F (C(F, S)) < finrank F A ∧
    ∃ U : Set (C(F, S)), IsClopen U ∧ IsClopen (conjugationSaturation (Subtype.val '' U : Set A)) ∧
      X₀ ∈ (Subtype.val '' U : Set A) ∧
      IsOpenMap (lieConjugationOnSlice (C(F, S)) U) ∧
      (∀ g : (C(F, S))ˣ, ∀ X ∈ U, conjugationHomeomorph g X ∈ U) ∧
      (∀ X ∈ U, Injective (sliceIntertwiner X X)) ∧
      ∀ (g : Aˣ) (X Y : C(F, S)), X ∈ U → Y ∈ U →
        conjugationHomeomorph g X.val = Y.val → (g : A) ∈ C(F, S) := by
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : CompleteSpace A := FiniteDimensional.complete F A
  have hn : 0 < finrank F A := by
    apply finrank_pos_iff_exists_ne_zero.2
    refine ⟨X₀, fun h => ?_⟩
    exact h₀ 0 (Subalgebra.zero_mem _) (by simp [h])
  obtain ⟨p, hp, S, hSS, hN, V, c, hV, hb₀, hc, he₀, hroot⟩ :=
    semisimplePolynomialSelector F A hn X₀
  let B := C(F, S)
  let s : B := ⟨S, mem_centralizer_of_commute (Commute.refl S)⟩
  have hBss : IsSemisimpleRing B := isSemisimpleRing_centralizer_of_isSemisimple hSS
  have hBdim : finrank F B < finrank F A := finrank_centralizer_lt fun hS => h₀ S hS hN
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
    exact hroot X₀ hb₀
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
  have hX₀comm : Commute S X₀ :=
    (show r X₀ = S from he₀) ▸ (commute_of_commute_aeval (Commute.refl X₀) _).symm
  let X₀' : B := ⟨X₀, mem_centralizer_of_commute hX₀comm⟩
  have hX₀U : X₀' ∈ U := (hUmem X₀').mpr ⟨hb₀, he₀⟩
  have hCompl := isCompl_centralizer_range_adjoint hSS
  have hInj (X : B) (hX : X ∈ U) : Injective (sliceIntertwiner X X) :=
    injective_sliceIntertwiner_of_polynomial hCompl X _ ((hUmem X).mp hX).2
  refine ⟨S, hSS, hBss, hBdim, U, hU, hΩeq.symm ▸ hΩ, ⟨X₀', hX₀U, rfl⟩,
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

theorem lieSemisimpleSliceNeighborhood : LieSemisimpleSliceNeighborhoodStatement.{u, v} := by
  intro F _ _ _ _ A _ _ _ _ X₀ h₀
  obtain ⟨S, hSS, hBss, hBdim, U, hU, hΩ, hX₀, hOpen, hInv, hInj, hTransport⟩ :=
    exists_lieSemisimpleSliceNeighborhood_mem F A X₀ h₀
  obtain ⟨Y, hY, rfl⟩ := hX₀
  exact ⟨S, hSS, hBss, hBdim, U, ⟨Y, hY⟩, hU, hΩ,
    subset_conjugationSaturation _ ⟨Y, hY, rfl⟩, hOpen, hInv, hInj, hTransport⟩

end Langlands.HarmonicAnalysis.UnitConjugation
