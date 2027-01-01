import Langlands.Representation.RealReductive.CayleySignAction
import Langlands.Representation.RealReductive.CayleyLeviRotation
import Langlands.Representation.RealReductive.CayleyTransformCartan

/-! # Correcting the action of a sign representative on a split coroot -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical TensorProduct Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists
open private coroot_ne_zero from Langlands.Representation.RealReductive.RealCartanInverseCayley
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
  {S : ParabolicPair R} (F : S.RelativeCorootFamily n) {s : Fin n → ZMod 2} {g : G}
  {t : LieSubalgebra ℝ R.lieAlgebra}
set_option maxHeartbeats 2000000

theorem commute {i j : Fin n} (hij : i ≠ j) :
    ⁅(F.C i).compactDirection, (F.C j).positive⁆ = 0 := by
  obtain ⟨ha,hs,hna,hns⟩ := F.ho hij
  exact (F.C i).lie_compactDirection_positive_eq_zero_of_strong_orthogonality
    (F.C j) (F.hr i) (F.hr j) ha hs hna hns

theorem root_coroot_eq_zero {i j : Fin n} (hij : i ≠ j) : F.α i (F.C j).coroot = 0 :=
  Complex.ext (re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero (F.C i) (F.C j)
    (F.commute hij)) ((F.hr i).2 _)

/-- The Cartan of the ambient group obtained by transforming the selected roots. -/
def IsRelativeTransformedCartan (t : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  R.IsThetaStableCartan t ∧ ∀ X : R.lieAlgebra, X ∈ t ↔
    ∃ Z : F.h, (∀ j, (F.α j Z).re = 0) ∧ ∃ r : Fin n → ℝ,
      X = (Z : R.lieAlgebra) + ∑ j, r j • (F.C j).compactDirection

theorem exists_relativeTransformedCartan : ∃ t, F.IsRelativeTransformedCartan t := by
  obtain ⟨t,ht,hm,_⟩ := exists_iteratedInverseCayleyCartan n F.hh F.α F.C F.hr F.ho
  exact ⟨t,ht,hm⟩

variable {F}

theorem IsRelativeTransformedCartan.smul_direction (ht : F.IsRelativeTransformedCartan t)
    (i : Fin n) (x : ℝ) : x • (F.C i).compactDirection ∈ t := by
  exact (ht.2 _).mpr ⟨0, by simp, Pi.single i x, by simp [Pi.single_apply, ite_smul]⟩

private theorem RealizesSigns.map_expansion (hs : F.RealizesSigns s g) (Z : F.h)
    (hz : ∀ i, (F.α i Z).re = 0) (r : Fin n → ℝ) :
    R.adjoint g ((Z : R.lieAlgebra) + ∑ i, r i • (F.C i).compactDirection) =
    (Z : R.lieAlgebra) + ∑ i, (if s i = 0 then r i else -r i) • (F.C i).compactDirection := by
  rw [map_add, hs.1 Z hz, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hs.2 i]
  split <;> simp

theorem RealizesSigns.normalizes (hs : F.RealizesSigns s g) (ht : F.IsRelativeTransformedCartan t) :
    R.conjSubalgebra g t = t := by
  apply conjSubalgebra_eq_of_mapsTo
  intro X hX
  obtain ⟨Z,hz,r,rfl⟩ := (ht.2 X).mp hX
  exact (ht.2 _).mpr ⟨Z,hz,_,hs.map_expansion Z hz r⟩

theorem RealizesSigns.conj_root (hs : F.RealizesSigns s g) (ht : F.IsRelativeTransformedCartan t)
    (i : Fin n) :
    R.cartanConjForms (hs.normalizes ht) ((F.C i).iteratedInverseCayleyRoot t) =
      if s i = 0 then (F.C i).iteratedInverseCayleyRoot t else
        -(F.C i).iteratedInverseCayleyRoot t := by
  apply LinearMap.ext
  intro Y
  obtain ⟨X,rfl⟩ := (R.cartanConjLieEquiv (hs.normalizes ht)).surjective Y
  obtain ⟨Z,hz,r,hX⟩ := (ht.2 X).mp X.property
  have he := hs.map_expansion Z hz r
  rw [← hX, ← R.coe_cartanConjLieEquiv (hs.normalizes ht)] at he
  have h := iteratedInverseCayleyRoot_apply (C := t) F.C (fun _ _ hij => F.commute hij) F.hh.1 i
  let E := R.cartanConjLieEquiv (hs.normalizes ht)
  let β := (F.C i).iteratedInverseCayleyRoot t
  change R.cartanConjForms (hs.normalizes ht) β (E X) = (if s i = 0 then β else -β) (E X)
  unfold β E
  rw [cartanConjForms_apply_cartanConjLieEquiv, h X Z r hX]
  by_cases hi : s i = 0 <;> simp [hi, h _ Z _ he]

theorem IsRelativeTransformedCartan.wallPlaneVector_mem (ht : F.IsRelativeTransformedCartan t)
    (i : Fin n) :
    (F.C i).wallPlaneVector Complex.I ∈ R.rootSpace t ((F.C i).iteratedInverseCayleyRoot t) ∧
    (F.C i).wallPlaneVector (-Complex.I) ∈ R.rootSpace t (-(F.C i).iteratedInverseCayleyRoot t) := by
  obtain ⟨hβ,_,hp,_⟩ := iteratedInverseCayleyRoot_isNoncompact F.C (fun _ _ h => F.commute h)
    F.hh ht.1 ht.2 i
  let β := (F.C i).iteratedInverseCayleyRoot t
  let H := ((F.C i).coroot : R.lieAlgebra)
  let V := (F.C i).positive + R.daggerLie (F.C i).positive
  have hbr (Z : t) : ⁅(Z : R.lieAlgebra), H⁆ = -(β Z).im • V ∧
      ⁅(Z : R.lieAlgebra), V⁆ = (β Z).im • H := by
    obtain ⟨h1,h2⟩ := hp.2.2.2.1 Z
    rw [lie_smul, smul_comm _ ((2 : ℝ)⁻¹)] at h1 h2
    exact ⟨smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h1,
      smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h2⟩
  have hn : R.IsImaginaryCartanRoot t (-β) :=
    ⟨isCartanRoot_neg ht.1 hβ.1.1, fun Z => by simp [β, hβ.1.2 Z]⟩
  constructor
  · simpa only [wallPlaneVector, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using!
      rootPlane_mem_cartanRootSpace hβ.1 hbr
  · have hm := rootPlane_mem_cartanRootSpace (U := H) (V := -V) hn (by
      intro Z
      simp [(hbr Z).1, (hbr Z).2])
    simpa only [wallPlaneVector, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul] using! hm

private theorem RealizesSigns.exists_plane_smul (hs : F.RealizesSigns s g)
    (ht : F.IsRelativeTransformedCartan t) (i : Fin n) :
    ∃ a c : ℂ, a.re = 0 ∧ c ≠ 0 ∧ R.complexAdjoint g ((F.C i).wallPlaneVector Complex.I) =
      c • (F.C i).wallPlaneVector a := by
  let P := F.C i
  let β := P.iteratedInverseCayleyRoot t
  let γ := R.cartanConjForms (hs.normalizes ht) β
  have hr : R.IsRoot t β :=
    (iteratedInverseCayleyRoot_isNoncompact F.C (fun _ _ h => F.commute h) F.hh ht.1 ht.2 i).1.1.1
  obtain ⟨a,ha,hm⟩ : ∃ a : ℂ, a.re = 0 ∧ P.wallPlaneVector a ∈ R.rootSpace t γ := by
    unfold γ β P
    rw [hs.conj_root ht i]
    split
    · exact ⟨Complex.I,rfl,(ht.wallPlaneVector_mem i).1⟩
    · exact ⟨-Complex.I,by simp,(ht.wallPlaneVector_mem i).2⟩
  have hr' := (R.isRoot_cartanConjForms_iff (hs.normalizes ht) β).mpr hr
  have hd : Module.finrank ℂ (R.rootSpace t γ) = 1 := R.finrank_cartanRootSpace_eq_one ht.1 hr'
  have hv : R.complexAdjoint g (P.wallPlaneVector Complex.I) ∈ R.rootSpace t γ :=
    (R.complexAdjoint_mem_rootSpace_conj_iff (hs.normalizes ht) β _).mpr (ht.wallPlaneVector_mem i).1
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hd hm (P.wallPlaneVector_ne_zero ha),
    Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  refine ⟨a,c,ha,?_,hc.symm⟩
  intro hc₀
  rw [hc₀, zero_smul] at hc
  apply P.wallPlaneVector_ne_zero (a := Complex.I) rfl
  exact (R.complexAdjoint g).injective (hc.symm.trans (map_zero _).symm)

/-- Right multiplication by a rotation in the chosen compact direction
makes the representative fix the original split coroot. -/
theorem RealizesSigns.exists_rotation (hs : F.RealizesSigns s g) (i : Fin n) :
    ∃ x : ℝ, R.adjoint (g * R.exp (x • (F.C i).compactDirection))
      ((F.C i).coroot : R.lieAlgebra) = (F.C i).coroot := by
  obtain ⟨t,ht⟩ := F.exists_relativeTransformedCartan
  obtain ⟨a,c,ha,hc,hv⟩ := hs.exists_plane_smul ht i
  let P := F.C i
  let H := (P.coroot : R.lieAlgebra)
  let β := P.iteratedInverseCayleyRoot t
  let x := -c.arg / 2
  let Y : t := ⟨x • P.compactDirection, ht.smul_direction i x⟩
  have hβ : β Y = -(c.arg * Complex.I) := by
    have h := iteratedInverseCayleyRoot_apply F.C (fun _ _ h => F.commute h) F.hh.1 i Y 0
      (Pi.single i x) (by simp [Pi.single_apply, ite_smul, Y, P])
    rw [show β Y = _ from h, Pi.single_eq_same]
    dsimp only [x]
    push_cast
    ring
  have hp : Complex.exp (β Y) * c = (‖c‖ : ℂ) := by
    rw [hβ, Complex.exp_neg]
    calc
      _ = (Complex.exp (c.arg * Complex.I))⁻¹ * ((‖c‖ : ℂ) * Complex.exp (c.arg * Complex.I)) :=
        congrArg ((Complex.exp (c.arg * Complex.I))⁻¹ * ·) (Complex.norm_mul_exp_arg_mul_I c).symm
      _ = _ := by rw [mul_comm (‖c‖ : ℂ), inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  let k := g * R.exp (x • P.compactDirection)
  have hrot : R.complexAdjoint k (P.wallPlaneVector Complex.I) =
      (‖c‖ : ℂ) • P.wallPlaneVector a := by
    have he := R.complexAdjoint_exp_apply_of_lie_eq_smul
      ((R.mem_rootSpace _).mp (ht.wallPlaneVector_mem i).1 Y)
    change R.complexAdjoint (R.exp (x • P.compactDirection)) _ = Complex.exp (β Y) • _ at he
    unfold k
    rw [R.complexAdjoint_mul_apply, he, map_smul, hv, smul_smul, hp]
  have he : R.adjoint k H = ‖c‖ • H := by
    simpa [wallPlaneVector, TensorProduct.smul_tmul', R.complexLieAlgebraCoefficient_tmul,
      R.complexAdjoint_tmul, ha, Complex.mul_re, H] using
      congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hrot
  have hn : (H : A) ≠ 0 := fun hzero => coroot_ne_zero P (Subtype.ext hzero)
  have hpos := (S.traceForm_self_pos_of_mem (P.corootInSplitPart S F.hS).property hn).ne'
  have htrace := R.traceForm_adjoint k H H
  rw [he, show ((‖c‖ • H : R.lieAlgebra) : A) = ‖c‖ • (H : A) from rfl,
    traceForm_smul_left, traceForm_comm (H : A), traceForm_smul_left, ← mul_assoc] at htrace
  have hsq : ‖c‖ ^ 2 = 1 := mul_right_cancel₀ hpos (by rw [sq, one_mul]; exact htrace)
  have h1 : ‖c‖ = 1 := by
    rcases sq_eq_one_iff.mp hsq with h|h
    · exact h
    · linarith [norm_pos_iff.mpr hc]
  rw [h1, one_smul] at he
  exact ⟨x,he⟩

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
