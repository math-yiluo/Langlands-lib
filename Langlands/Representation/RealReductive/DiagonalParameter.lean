import Langlands.Representation.RealReductive.CorootDescent
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Basis.Prod

/-! # The central parameter at a lowest compact highest weight -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution

open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {K : LieSubalgebra ℂ L} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H}
  {Y : H} {μ : Module.Dual ℂ H}

/-- Coordinates on a Cartan pair and its ambient Lie algebras in which the
smaller Lie algebra is the diagonal in a product of two copies. -/
structure DiagonalCartan (j : Q →ₗ⁅ℂ⁆ L) (H : LieSubalgebra ℂ Q) (K : LieSubalgebra ℂ L) where
  E : L ≃ₗ⁅ℂ⁆ Q × Q
  T : K ≃ₗ[ℂ] H × H
  diag : ∀ x, E (j x) = (x,x)
  cartan : ∀ z : K, E z.val = ((T z).1.val,(T z).2.val)

namespace DiagonalCartan
variable (P : DiagonalCartan j H K)

include P in
theorem injective : Function.Injective j := by
  intro x y h
  have he := congrArg P.E h
  rw [P.diag,P.diag] at he
  exact congrArg Prod.fst he

theorem diag_apply (x : H) : (P.T.symm (x,x)).val = j x := by
  apply (show Function.Injective P.E from P.E.injective)
  rw [P.cartan,P.T.apply_symm_apply,P.diag]

private def changeBasis : (Q × Q) ≃ₗ[ℂ] (Q × Q) where
  toFun x := (x.1 + x.2,x.1 - x.2)
  invFun x := ((2 : ℂ)⁻¹ • (x.1 + x.2),(2 : ℂ)⁻¹ • (x.1 - x.2))
  left_inv x := by ext <;> dsimp <;> module
  right_inv x := by ext <;> dsimp <;> module
  map_add' x y := by ext <;> dsimp <;> abel
  map_smul' c x := by simp [smul_add,smul_sub]

include P in
/-- The diagonal and anti-diagonal have identical adjoint weights. -/
theorem exists_basis (hH : IsSplitCartan H) (B : WeightBasis H) :
    ∃ S : SymmetricWeightBasis j B (Fin B.n), S.w = B.w := by
  let b := (B.b.prod B.b).map (changeBasis.trans P.E.symm.toLinearEquiv)
  have hl (a) : P.E (b (.inl a)) = (B.b a,B.b a) := by
    simp [b,Module.Basis.prod_apply,changeBasis]
  have hr (a) : P.E (b (.inr a)) = (B.b a,-B.b a) := by
    simp [b,Module.Basis.prod_apply,changeBasis]
  refine ⟨⟨hH,b,fun a => P.E.injective ((hl a).trans (P.diag _).symm),B.w,?_,?_⟩,rfl⟩
  · intro t a
    apply (show Function.Injective P.E from P.E.injective)
    rw [P.E.map_lie, P.diag, map_smul, hr]
    have he : ⁅(t : Q),B.b a⁆ = B.w a t • B.b a := (LieModule.mem_weightSpace _ _).mp (B.mem a) t
    change (⁅(t : Q),B.b a⁆,⁅(t : Q),-B.b a⁆) = (B.w a t • B.b a, B.w a t • -B.b a)
    rw [lie_neg, he, smul_neg]
  · intro a c
    refine ⟨⁅B.b a,B.b c⁆,(show Function.Injective P.E from P.E.injective) ?_⟩
    rw [P.E.map_lie,hr,hr,P.diag]
    change (⁅B.b a,B.b c⁆,⁅-B.b a,-B.b c⁆) = _
    rw [neg_lie, lie_neg, neg_neg]

end DiagonalCartan

variable [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (F : UnitaryForm (π.comp j))
  {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}

open private OppositeFlag.propagate from Langlands.Representation.RealReductive.VoganLieDescent

private theorem flag_nonvanishing (S : SymmetricWeightBasis j B (Fin B.n)) (hw : S.w = B.w)
    (hi : Function.Injective j) (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j)) (hr : IsRealRegular H Y)
    (hm : IsLowestShifted H S.split B (π.comp j) Y μ)
    {I : Type*} (C : VoganLieResolution π I)
    (D : OppositeFlag j Y (corootDirection S.split μ)
      ((S.removalOrder Y (corootDirection S.split μ)).reverse.map S.w)) :
    ¬ C.Acyclic D.E (D.p.dualMap (μ + ((S.removalOrder Y
      (corootDirection S.split μ)).reverse.map S.w).sum)) := by
  obtain ⟨v,hv⟩ := hm.1
  apply OppositeFlag.propagate D F C hb hy hv
  intro s hsl hn
  by_contra hc
  obtain ⟨T,ht,ha,he⟩ := S.subset_of_shift hsl hn
  rw [hw] at ha he
  obtain ⟨ν,⟨u,hu⟩,w,h⟩ := (D.conditions (μ + s.sum)).weyl_of_not_acyclic S.split hr B hi hl
    (F.hasDisjointSubspaces hl) (μ + s.sum) (fun t => congrArg (μ + s.sum) (D.cartan t).2) hc
  apply hm.no_shift S.split B hl hr ht ha hu w
  rw [h,he,add_right_comm]

open private character_eq from Langlands.Representation.RealReductive.VoganLieImaginary

/-- Some Weyl conjugate of the central parameter takes the real value of the
compact highest weight on its dual direction. -/
theorem DiagonalCartan.parameter (P : DiagonalCartan j H K)
    (hH : IsSplitCartan H) (hK : IsSplitCartan K)
    (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j)) (hr : IsRealRegular H Y)
    (hm : IsLowestShifted H hH B (π.comp j) Y μ) {Λ : Module.Dual ℂ K}
    (hp : IsHarishChandraParameter K Λ ψ)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      lift ℂ π z.val v = ψ z • v) :
    ∃ w : rootReflectionGroup K, (w.val Λ (P.T.symm (corootDirection hH μ,
      corootDirection hH μ))).re = corootNormSq hH μ := by
  let := hK.hasCentralRadical
  let X := corootDirection hH μ
  let Z := P.T.symm (X,X)
  have hz : (Z : L) = j X := P.diag_apply X
  obtain ⟨S,hw⟩ := P.exists_basis hH B
  obtain ⟨τ,hτ⟩ := S.complementary_neg
  obtain ⟨v,hv⟩ := hm.1
  have hc := hv.coroot_chamber hH B hl hr
  obtain ⟨D⟩ := S.oppositeFlag hc
  obtain ⟨C⟩ := VoganLieResolution.nonempty π
  have hn := flag_nonvanishing F S hw P.injective hb hy hl hr hm C D
  have hr' (a) : (B.w a X).im = 0 := by
    by_cases ha : ⇑(B.w a) = 0
    · rw [show B.w a = 0 from LinearMap.coe_injective ha]; rfl
    obtain ⟨i,hi⟩ := exists_reflectionRoot B hH a ha
    rw [← hi]; exact root_corootDirection_im hH μ i
  have hg : IsRealAdBasis Z.val S.b (fun a => (S.weight a X).re) := by
    rw [hz]
    apply S.realAdBasis
    rintro (a|a)
    · exact hr' a
    · change (S.w a X).im = 0
      rw [hw]; exact hr' a
  obtain ⟨A⟩ := hK.nonempty_weightBasis
  have ha : RealGrading A Z := fun a =>
    hg.real_eigenvalue (A.b.ne_zero a) ((LieModule.mem_weightSpace _ _).mp (A.mem a) Z)
  let σ := μ + ((S.removalOrder Y X).reverse.map S.w).sum
  have hZ : Z.val ∈ D.E := hz.symm ▸ D.flag.le (D.cartan X).1
  obtain ⟨ν,hν,he⟩ := C.parameter_of_negative hK ha ψ hs hZ (χ := D.p.dualMap σ) (by
    intro y r h he
    rw [hz] at he
    obtain ⟨hy,hp⟩ := D.negative y r h he
    refine ⟨hy,?_⟩
    change σ (D.p y) = 0
    rw [hp,map_zero]) hn
  obtain ⟨w,heq⟩ := (highestWeightParameterCharacter_eq_iff hK Λ ν).mp
    ((character_eq hK hp).trans (character_eq hK hν).symm)
  refine ⟨w,?_⟩
  change (w.val Λ Z).re = (μ X).re
  change ν Z = σ (D.p Z.val) + A.rho Z Z at he
  rw [heq,he,Complex.add_re,hz,(D.cartan X).2,ha.half_sum hg]
  have heval := S.grading_evaluation hc hτ μ
  rw [LinearMap.add_apply μ (B.rho Y), Complex.add_re, hc.rho, hw] at heval
  simpa only [σ, X, hw, halfPositiveSum, add_sub_cancel_right] using heval

end Langlands.RealReductive.VoganLieResolution
