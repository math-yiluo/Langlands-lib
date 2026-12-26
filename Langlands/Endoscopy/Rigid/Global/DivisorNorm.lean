import Langlands.Endoscopy.Rigid.Global.TorusCoefficients
import Langlands.Endoscopy.Rigid.YbarPlusTorNormProof

/-! # Norm-zero divisors at a splitting level

The finite-level norm criterion in the proof of Kaletha, *Global rigid
inner forms*, Theorem 3.7.3.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData Finsupp

universe u t

variable {Y : Type t} [AddCommGroup Y]

namespace CocharacterData

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] (C : CocharacterData Γ Y)

theorem translate_mul (σ τ : Γ) (f : X →₀ Y) :
    C.translate (σ * τ) f = C.translate σ (C.translate τ f) := by
  have he : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← he, map_sum, map_sum, map_sum]
  simp only [translate_single, mul_smul, map_mul, Module.End.mul_apply]

theorem degree_translate (σ : Γ) (f : X →₀ Y) :
    degree (C.translate σ f) = C.act σ (degree f) := by
  have he : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum]
  simp only [translate_single, degree_single]

omit [MulAction Γ X] in
/-- A divisor has a common nonzero multiple in the smaller lattice when
each coefficient does. -/
theorem multiple_inner (h : ∀ y : Y, ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ C.inner) (f : X →₀ Y) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ x, (m • f) x ∈ C.inner := by
  classical
  induction f using Finsupp.induction with
  | zero => exact ⟨1, one_ne_zero, fun x => by simp⟩
  | single_add a y f _ _ ih =>
    obtain ⟨m, hm, hy⟩ := h y
    obtain ⟨n, hn, hf⟩ := ih
    refine ⟨m * n, mul_ne_zero hm hn, fun x => ?_⟩
    rw [smul_add, Finsupp.add_apply]
    apply C.inner.add_mem
    · rw [mul_comm, mul_smul, Finsupp.smul_apply, Finsupp.smul_single]
      apply C.inner.smul_mem
      by_cases hx : a = x
      · simpa only [hx, single_eq_same] using hy
      · simp [single_eq_of_ne (Ne.symm hx)]
    · rw [mul_smul, Finsupp.smul_apply]
      exact C.inner.smul_mem _ (hf x)

end CocharacterData

namespace Index

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {i : Index F} {C : CocharacterData Gal(AlgebraicClosure F/F) Y} (hs : i.Splits C)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "X" => i.PlacesAbove ι

variable (i C ι) in
/-- Sum of simultaneous translates of the positions and coefficients. -/
def divisorNorm : (X →₀ Y) →ₗ[ℤ] (X →₀ Y) :=
  ∑ q : i.level.Quot, C.translate (Quotient.out q)

theorem divisorNorm_apply (f : X →₀ Y) :
    divisorNorm ι i C f = ∑ q : i.level.Quot, C.translate (Quotient.out q) f :=
  LinearMap.sum_apply _ _ _

include hs

theorem Splits.translate_eq {σ τ : Γ} (he : i.quotient σ = i.quotient τ) (f : X →₀ Y) :
    C.translate σ f = C.translate τ f := by
  have he' : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← he', map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [translate_single, translate_single, hs σ τ he]
  exact congrArg (fun q => single (i.shift ι q x) (C.act τ (f x))) he

theorem Splits.translate_out (σ : Γ) (q : i.level.Quot) (f : X →₀ Y) :
    C.translate (Quotient.out (i.quotient σ * q)) f =
      C.translate σ (C.translate (Quotient.out q) f) := by
  rw [← translate_mul]
  apply hs.translate_eq
  rw [map_mul, show i.quotient (Quotient.out q) = q from Quotient.out_eq q]
  exact Quotient.out_eq _

theorem Splits.norm_translate (σ : Γ) (f : X →₀ Y) :
    divisorNorm ι i C (C.translate σ f) = divisorNorm ι i C f := by
  rw [divisorNorm_apply, divisorNorm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight (i.quotient σ)) _ _ fun q => ?_
  rw [← translate_mul]
  apply hs.translate_eq
  rw [map_mul, show i.quotient (Quotient.out q) = q from Quotient.out_eq q]
  exact (Quotient.out_eq _).symm

variable (ι) in
theorem Splits.relations_le_ker_norm : C.relations X ≤ LinearMap.ker (divisorNorm ι i C) := by
  have hδ (σ : Γ) (x : X) (y : Y) : divisorNorm ι i C (C.delta σ x y) = 0 := by
    rw [delta_apply, ← translate_single, map_sub, hs.norm_translate, sub_self]
  apply Submodule.span_le.mpr
  rintro d ⟨σ, x, y, _, (⟨z, rfl⟩ | ⟨_, rfl⟩)⟩ <;> apply LinearMap.mem_ker.mpr
  · rw [map_sub, hδ, hδ, sub_zero]
  · exact hδ _ _ _

theorem Splits.norm_zero_of_torsion [Module.IsTorsionFree ℤ Y] {D : Set X} (f : X →₀ Y)
    (hf : f ∈ C.numerator D) (ht : C.divisorClass D f hf ∈ Submodule.torsion ℤ (C.plus D)) :
    divisorNorm ι i C f = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp ht
  rw [Submonoid.smul_def] at ha
  have hm : (a : ℤ) • f ∈ C.relations X := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact congrArg Subtype.val ha
  have hz := LinearMap.mem_ker.mp (hs.relations_le_ker_norm ι hm)
  rw [map_smul] at hz
  ext x
  apply smul_right_injective Y (nonZeroDivisors.coe_ne_zero a)
  simpa only [Finsupp.smul_apply, Finsupp.zero_apply, smul_zero] using congrArg (fun d => d x) hz

omit hs in
theorem torsion_of_norm_zero {D : Set X} (f : X →₀ Y) (hf : f ∈ C.numerator D)
    (hm : ∀ y : Y, ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ C.inner) (hz : divisorNorm ι i C f = 0) :
    C.divisorClass D f hf ∈ Submodule.torsion ℤ (C.plus D) := by
  obtain ⟨m, hm, hmem⟩ := C.multiple_inner hm f
  have ha (q : i.level.Quot) : C.translate (Quotient.out q) (m • f) - m • f ∈ C.relations X :=
    C.augmentation_le (Submodule.subset_span ⟨Quotient.out q, m • f,
      by rw [map_smul, hf.1, smul_zero], hmem, rfl⟩)
  have hsum := (C.relations X).sum_mem (t := Finset.univ) (fun q _ => ha q)
  rw [Finset.sum_sub_distrib, ← divisorNorm_apply, map_smul, hz, smul_zero, zero_sub,
    Submodule.neg_mem_iff, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℤ,
    ← mul_smul] at hsum
  have hc : (Fintype.card i.level.Quot : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (Submodule.mem_torsion_iff _).mpr ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hc hm)⟩,
    Subtype.ext ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul] at hsum
  exact hsum

end Index

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {i : Index F} {T : TorusObject F}

local notation "K" => AlgebraicClosure F
local notation "C" => torusCoefficients (AlgebraicClosure F) T.q

theorem torus_multiple_inner (hT : T.IsValid K) (y : Ylat F K T.Sbar) :
    ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ (C).inner := by
  have hS : IsTorus (baseChanged F K T.S).toGrp := hT.isTorus.baseChange
  have hB : IsTorus (baseChanged F K T.Sbar).toGrp := hT.isTorus_bar.baseChange
  have hu : ∃ c : Kˣ, c ≠ 1 := ⟨-1, by
    intro h
    have := congrArg Units.val h
    change (-1 : K) = 1 at this
    norm_num at this⟩
  obtain ⟨m, x, hm, hx⟩ := RationalCocharacterLift.exists_cocharacterMapInt_eq_smul K
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map T.q) hS hB
    (YbarPlusTorNorm.baseChange_surjective T hT) hu y
  exact ⟨m, hm, x, hx⟩

theorem torus_torsion_iff_norm (hT : T.IsValid K) (hs : i.Splits C)
    {D : Set (i.PlacesAbove ιF)} (f : i.PlacesAbove ιF →₀ Ylat F K T.Sbar)
    (hf : f ∈ (C).numerator D) :
    (C).divisorClass D f hf ∈ Submodule.torsion ℤ ((C).plus D) ↔
      Index.divisorNorm ιF i C f = 0 := by
  have : Module.IsTorsionFree ℤ (Ylat F K T.Sbar) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K
      (IsTorus.baseChange («K» := K) hT.isTorus_bar)
  exact ⟨hs.norm_zero_of_torsion f hf, Index.torsion_of_norm_zero f hf (torus_multiple_inner hT)⟩

end Langlands.Endoscopy.Rigid.Global
