import Langlands.Representation.RealReductive.VoganSelfAdjoint
import Langlands.Representation.RealReductive.VoganLieImaginary

/-! # Imaginary parameters on the Cartan of an induced representation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open LieAlgebra Langlands.Algebra.LieCentralRadical
open scoped TensorProduct ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The element with given real and imaginary parts in an embedded complexification. -/
def cartanVector {L : Type u} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L) (x y : H) :
    (baseChangeHom (K := ℂ) H.incl).range :=
  (baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y)

variable (H : LieSubalgebra ℝ R.lieAlgebra)

theorem cartanVector_val (x y : H) :
    (cartanVector H x y : R.complexLieAlgebra) =
      (1 : ℂ) ⊗ₜ[ℝ] (x : R.lieAlgebra) + Complex.I ⊗ₜ[ℝ] (y : R.lieAlgebra) := by
  change baseChangeHom (K := ℂ) H.incl (_ + _) = _
  rw [map_add]; rfl

theorem exists_cartanVector (X : ((baseChangeHom (K := ℂ) H.incl).range)) : ∃ x y : H, X = cartanVector H x y := by
  obtain ⟨p,rfl⟩ := (baseChangeHom (K := ℂ) H.incl).surjective_rangeRestrict X
  induction p using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨z.re • x,z.im • x,congrArg _ ?_⟩
    rw [← TensorProduct.smul_tmul,← TensorProduct.smul_tmul,← TensorProduct.add_tmul]
    simp [Complex.real_smul]
  | add p q hp hq =>
    obtain ⟨x,y,hp⟩ := hp
    obtain ⟨a,b,hq⟩ := hq
    refine ⟨x+a,y+b,?_⟩
    rw [map_add,hp,hq]
    unfold cartanVector
    rw [← map_add,TensorProduct.tmul_add,TensorProduct.tmul_add]
    congr 1
    abel

private theorem cartanVector_coeff (x y : H) :
    R.complexLieAlgebraCoefficient Complex.reLm (cartanVector H x y) = x.val ∧
    R.complexLieAlgebraCoefficient Complex.imLm (cartanVector H x y) = y.val := by
  rw [cartanVector_val,map_add,map_add]
  simp only [RealReductiveGroup.complexLieAlgebraCoefficient_tmul]
  change (1 : ℝ) • x.val + (0 : ℝ) • y.val = _ ∧ (0 : ℝ) • x.val + (1 : ℝ) • y.val = _
  simp

variable {P : ParabolicPair R} {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H)
  (he : ∀ (a : P.splitPart) (t : T), ((e (a,t) : R.lieAlgebra) : A) =
    (a : A) + ((t : P.zeroLevi.lieAlgebra) : A))
  (hk : ∀ t : T, t.val ∈ P.zeroLevi.realKAlgebra)
include he hk

private theorem dagger_cartanVector (a b : P.splitPart) (t s : T) :
    R.complexDagger (cartanVector H (e (a,t)) (e (b,s))) =
      (cartanVector H (e (a,-t)) (e (-b,s)) : R.complexLieAlgebra) := by
  have hd (c : P.splitPart) (u : T) : R.daggerLie (e (c,u)) = (e (c,-u)).val := by
    apply Subtype.ext
    rw [R.coe_daggerLie,he,he,map_add,P.dagger_eq _ c.property]
    have hu := P.zeroLevi.mem_realKAlgebra.mp (hk u)
    rw [P.zeroLevi_dagger] at hu
    rw [hu]; rfl
  rw [cartanVector_val,cartanVector_val,map_add,R.complexDagger_tmul,R.complexDagger_tmul,
    map_one,Complex.conj_I,hd,hd,TensorProduct.neg_tmul,← TensorProduct.tmul_neg]
  have heq : (-b,s) = -(b,-s) := by simp
  rw [heq,map_neg]; rfl

/-- Only the real split part and the imaginary compact part can occur in
    a real grading belonging to the derived algebra. -/
theorem RealGrading.inducing_parts {X : ((baseChangeHom (K := ℂ) H.incl).range)} {B : Langlands.Algebra.HarishChandra.WeightBasis ((baseChangeHom (K := ℂ) H.incl).range)}
    (hr : RealGrading B X) (hd : X.val ∈ derivedSeries ℂ R.complexLieAlgebra 1) :
    ∃ (a : P.splitPart) (t : T), X = cartanVector H (e (a,0)) (e (0,t)) ∧
      (e (0,t)).val ∈ derivedSeries ℝ R.lieAlgebra 1 := by
  obtain ⟨x,y,rfl⟩ := exists_cartanVector H X
  obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective y
  have hh := dagger_cartanVector H e he hk a b t s
  have hfix := (hr.selfAdjoint R hd (by rw [hh]; exact Subtype.prop _)).2
  change R.complexDagger (cartanVector H (e (a,t)) (e (b,s))) - (cartanVector H (e (a,t)) (e (b,s))).val = 0 at hfix
  have heq := hh.symm.trans (sub_eq_zero.mp hfix)
  have ha := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) heq
  have hb := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) heq
  rw [(cartanVector_coeff H _ _).1,(cartanVector_coeff H _ _).1] at ha
  rw [(cartanVector_coeff H _ _).2,(cartanVector_coeff H _ _).2] at hb
  have ht : -t = t := congrArg Prod.snd (e.injective (Subtype.ext ha))
  have hb' : -b = b := congrArg Prod.fst (e.injective (Subtype.ext hb))
  have hz {V : Type u} [AddCommGroup V] [Module ℝ V] (v : V) (hv : -v = v) : v = 0 := by
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero,hv]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  obtain rfl : t = 0 := hz t ht
  obtain rfl : b = 0 := hz b hb'
  refine ⟨a,s,rfl,?_⟩
  have hm := coefficient_mem_derived R Complex.imLm hd
  rwa [(cartanVector_coeff H _ _).2] at hm

/-- The sum of an imaginary split exponent and a compact parameter vanishing
    on derived directions is imaginary on derived real gradings. -/
theorem imaginaryOnDerived_of_inducing
    (Λ : Module.Dual ℂ (baseChangeHom (K := ℂ) H.incl).range)
    (Λ₀ : Module.Dual ℂ (baseChangeHom (K := ℂ) T.incl).range) (ν : P.ComplexDual)
    (ha : ∀ (a : P.splitPart) (t : T),
      Λ ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e (a,t))) =
        Λ₀ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) + ν a)
    (hc : ∀ t : T, (e (0,t)).val ∈ derivedSeries ℝ R.lieAlgebra 1 →
      Λ₀ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) = 0)
    (hn : ∀ a, (ν a).re = 0) : ImaginaryOnDerived Λ := by
  intro X hd B hr
  obtain ⟨a,t,rfl,ht⟩ := hr.inducing_parts H e he hk hd
  have hi : Complex.I ⊗ₜ[ℝ] e (0,t) = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] e (0,t)) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [cartanVector,hi,map_add,map_smul,map_add,map_smul,ha,ha,hc t ht]
  rw [TensorProduct.tmul_zero,map_zero,map_zero]
  simp [hn]

end Langlands.RealReductive.VoganLieResolution
