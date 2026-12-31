import Langlands.Endoscopy.Weighted.AffinePowerBounds
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.Galois.Local.SeparableHenselian
import Langlands.Galois.Local.SpectralProof
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Integral frames over valuation rings of an algebraically closed field -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Langlands.Endoscopy.Weighted.CurvePowerBounds

variable {L K : Type u} [Field L] [Field K] {X P B Y Z : Scheme.{u}}

local notation "D" => Spec (CommRingCat.of L)
local notation "gen" V => Spec.map (CommRingCat.ofHom (algebraMap V L))

/-- Lift an arbitrary valuation-ring point through a smooth surjection. -/
theorem valuation_frame [IsAlgClosed L] (p : P ⟶ X) [Smooth p] [Surjective p]
    (V : ValuationSubring L) (r : Spec (CommRingCat.of V) ⟶ X) :
    ∃ w : Spec (CommRingCat.of V) ⟶ P, w ≫ p = r := by
  let : HenselianLocalRing V := Langlands.LocalGalois.Separable.sepClosed_henselian V
  let F := IsLocalRing.ResidueField V
  let : IsAlgClosed F := Langlands.LocalGalois.residue_isAlgClosed V
  obtain ⟨b, hb⟩ := Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective
    (pullback.snd p r) (Spec.algebraMap V F)
  obtain ⟨s, hs, -⟩ :=
    Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
      (IsLocalRing.residue_surjective (R := V)) (pullback.snd p r) b hb
  refine ⟨s ≫ pullback.fst p r, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

variable (k : Type u) [Field k] [Finite k] [Algebra k K] [Algebra.IsAlgebraic k K]
include k

/-- All valuations are trivial on an algebraic extension of a finite field. -/
theorem constant_mem (V : ValuationSubring L) (f : K →+* L) (x : K) : f x ∈ V := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact V.zero_mem
  rcases V.mem_or_inv_mem (f x) with h | h
  · exact h
  let E := IntermediateField.adjoin k ({x} : Set K)
  have : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have : Finite E := Module.finite_of_finite k
  let a : E := ⟨x, IntermediateField.subset_adjoin _ _ rfl⟩
  have ha : a ≠ 0 := fun e => hx (congrArg Subtype.val e)
  have ho : IsOfFinOrder (f x) := f.toMonoidHom.isOfFinOrder (E.val.toMonoidHom.isOfFinOrder
    (Units.isOfFinOrder_val.mpr (isOfFinOrder_of_finite (Units.mk0 a ha))))
  obtain ⟨n, hn, he⟩ := ho.exists_pow_eq_one
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have hne : f x ≠ 0 := (map_ne_zero_iff f f.injective).mpr hx
    have hh : (f x)⁻¹ ^ n = f x := by
      apply mul_left_cancel₀ (pow_ne_zero n hne)
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero n hne), ← pow_succ, he]
    rw [← hh]
    exact pow_mem h n

/-- Extend any field point of a universally closed scheme over algebraic constants. -/
theorem extend_point (t : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed t]
    (V : ValuationSubring L) (x : D ⟶ X) :
    ∃ r : Spec (CommRingCat.of V) ⟶ X, x = (gen V) ≫ r := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (x ≫ t)
  let a : K →+* V := f.hom.codRestrict V (constant_mem k V f.hom)
  have he : x ≫ t = (gen V) ≫ Spec.map (CommRingCat.ofHom a) := by
    rw [← hf, ← Spec.map_comp]
    rfl
  have h := ‹UniversallyClosed t›
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  let q : ValuativeCommSq t :=
    { R := V, K := L, i₁ := x, i₂ := Spec.map (CommRingCat.ofHom a), commSq := ⟨he⟩ }
  obtain ⟨⟨l⟩⟩ := h.1 q
  exact ⟨l.l, l.fac_left.symm⟩

omit k in
/-- A single closed embedding realizes a sequence in each frame of the given fibre. -/
def FrameRealization (p : P ⟶ X) (x : D ⟶ X) (u : Z ⟶ Y) (v : Z ⟶ D)
    {J : Scheme.{u}} (z : ℕ → (D ⟶ J)) (g : ℕ → (P ⟶ Y)) : Prop :=
  ∀ w : D ⟶ P, w ≫ p = x → ∃ i : J ⟶ Z, IsClosedImmersion i ∧
      (∀ n, z n ≫ i ≫ v = 𝟙 D) ∧ ∀ n, z n ≫ i ≫ u = w ≫ g n

/-- For each frame the sequence appears in the ambient affine fibre by a closed
immersion and is the evaluation of maps defined on the entire frame space. -/
theorem BoundedPowers.of_frames [Algebra k L] [IsAlgClosed L]
    (t : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed t]
    (p : P ⟶ X) [Smooth p] [Surjective p] (b : X ⟶ B)
    {f : Y ⟶ B} [IsAffineHom f] {x : D ⟶ X} {u : Z ⟶ Y} {v : Z ⟶ D}
    (h : IsPullback u v f (x ≫ b)) {J : Scheme.{u}} (z : ℕ → (D ⟶ J))
    (a : Γ(J, ⊤)) {c : L} (ha : ∀ n, valueAt (z n) a = c ^ n)
    (g : ℕ → (P ⟶ Y)) (hg : ∀ n, g n ≫ f = p ≫ b)
    (hi : FrameRealization p x u v z g) :
    BoundedPowers k c := by
  refine BoundedPowers.of_closed_fibre h z a ha ?_
  intro V _
  obtain ⟨r, hr⟩ := extend_point k t V x
  obtain ⟨w, hw⟩ := valuation_frame p V r
  obtain ⟨i, hci, hv, hu⟩ := hi ((gen V) ≫ w) (by rw [Category.assoc, hw, hr])
  refine ⟨r ≫ b, i, by rw [hr, Category.assoc], hci, hv, fun n => ⟨w ≫ g n, ?_, ?_⟩⟩
  · rw [Category.assoc, hg, ← Category.assoc, hw]
  · rw [hu, Category.assoc]

end Langlands.Endoscopy.Weighted.CurvePowerBounds
