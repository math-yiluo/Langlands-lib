import Langlands.Representation.RealReductive.VoganLieDominant

/-! # A Weyl invariant quadratic form on the real parts of coroot coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.VoganLieResolution

open Langlands.Algebra.HarishChandra LieModule

variable {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q] {H : LieSubalgebra ℂ Q}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {K : LieSubalgebra ℂ L}

/-- Transport roots and their normalized coroots across an isomorphism of Cartan pairs. -/
def transportRoot (E : Q ≃ₗ⁅ℂ⁆ L) (T : H ≃ₗ[ℂ] K)
    (hE : ∀ x : H, E (x : Q) = (T x : L)) (i : ReflectionRoot H) : ReflectionRoot K where
  root := i.root.comp T.symm.toLinearMap
  coroot := T i.coroot
  two := by change i.root (T.symm (T i.coroot)) = 2; rw [T.symm_apply_apply, i.two]
  bracket := by
    obtain ⟨e,f,he,hf,hef⟩ := i.bracket
    refine ⟨E e, E f, ?_, ?_, by rw [← E.map_lie, hef, hE]⟩
    · rw [mem_weightSpace] at he ⊢
      intro y
      obtain ⟨x,rfl⟩ := T.surjective y
      change ⁅(T x : L), E e⁆ = i.root (T.symm (T x)) • E e
      rw [← hE, ← E.map_lie, ← map_smul, T.symm_apply_apply]
      exact congrArg E (he x)
    · rw [mem_weightSpace] at hf ⊢
      intro y
      obtain ⟨x,rfl⟩ := T.surjective y
      change ⁅(T x : L), E f⁆ = -i.root (T.symm (T x)) • E f
      rw [← hE, ← E.map_lie, ← map_smul, T.symm_apply_apply]
      exact congrArg E (hf x)

/-- The induced bijection of normalized roots. -/
def rootEquiv (E : Q ≃ₗ⁅ℂ⁆ L) (T : H ≃ₗ[ℂ] K)
    (hE : ∀ x : H, E (x : Q) = (T x : L)) : ReflectionRoot H ≃ ReflectionRoot K where
  toFun := transportRoot E T hE
  invFun := transportRoot E.symm T.symm (by
    intro y
    obtain ⟨x,rfl⟩ := T.surjective y
    rw [T.symm_apply_apply, ← hE, E.symm_apply_apply])
  left_inv i := by
    apply ReflectionRoot.ext
    · ext x; change i.root (T.symm (T x)) = i.root x; rw [T.symm_apply_apply]
    · exact T.symm_apply_apply _
  right_inv i := by
    apply ReflectionRoot.ext
    · ext x; change i.root (T (T.symm x)) = i.root x; rw [T.apply_symm_apply]
    · exact T.apply_symm_apply _

variable [FiniteDimensional ℂ Q] (hC : IsSplitCartan H)

/-- The Cartan direction dual to a weight for the real coroot pairing. -/
def corootDirection (μ : Module.Dual ℂ H) : H :=
  letI := ReflectionRoot.finite hC
  letI := Fintype.ofFinite (ReflectionRoot H)
  ∑ i : ReflectionRoot H, ((μ i.coroot).re : ℂ) • i.coroot

/-- Sum of squares over all normalized roots, including both signs.
This ignores the central part of a weight. -/
def corootNormSq (μ : Module.Dual ℂ H) : ℝ := (μ (corootDirection hC μ)).re

section Sum
variable [f : Fintype (ReflectionRoot H)]

theorem corootDirection_apply (μ ν : Module.Dual ℂ H) :
    (ν (corootDirection hC μ)).re = ∑ i : ReflectionRoot H, (μ i.coroot).re * (ν i.coroot).re := by
  simp [corootDirection, map_sum, Complex.re_sum, Complex.mul_re]
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

theorem corootNormSq_eq (μ : Module.Dual ℂ H) :
    corootNormSq hC μ = ∑ i : ReflectionRoot H, (μ i.coroot).re ^ 2 := by
  simp only [corootNormSq, corootDirection_apply, sq]

end Sum

theorem corootDirection_symm (μ ν : Module.Dual ℂ H) :
    (ν (corootDirection hC μ)).re = (μ (corootDirection hC ν)).re := by
  let := ReflectionRoot.finite hC
  let := Fintype.ofFinite (ReflectionRoot H)
  simp only [corootDirection_apply, mul_comm]

theorem corootNormSq_add (μ ν : Module.Dual ℂ H) :
    corootNormSq hC (μ + ν) = corootNormSq hC μ + 2 * (ν (corootDirection hC μ)).re +
      corootNormSq hC ν := by
  let := ReflectionRoot.finite hC
  let := Fintype.ofFinite (ReflectionRoot H)
  simp only [corootNormSq_eq, corootDirection_apply, LinearMap.add_apply, Complex.add_re,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem corootDirection_le (μ ν : Module.Dual ℂ H) :
    2 * (ν (corootDirection hC μ)).re ≤ corootNormSq hC μ + corootNormSq hC ν := by
  let := ReflectionRoot.finite hC
  let := Fintype.ofFinite (ReflectionRoot H)
  rw [corootNormSq_eq, corootNormSq_eq, corootDirection_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg ((μ i.coroot).re - (ν i.coroot).re)]

theorem corootDirection_transport [FiniteDimensional ℂ L] (hK : IsSplitCartan K)
    (E : Q ≃ₗ⁅ℂ⁆ L) (T : H ≃ₗ[ℂ] K) (hE : ∀ x : H, E (x : Q) = (T x : L))
    (μ ν : Module.Dual ℂ K) :
    (ν (T (corootDirection hC (μ.comp T.toLinearMap)))).re = (ν (corootDirection hK μ)).re := by
  let := ReflectionRoot.finite hC
  let := Fintype.ofFinite (ReflectionRoot H)
  let := ReflectionRoot.finite hK
  let := Fintype.ofFinite (ReflectionRoot K)
  change ((ν.comp T.toLinearMap) _).re = _
  rw [corootDirection_apply, corootDirection_apply]
  exact Equiv.sum_comp (rootEquiv E T hE)
    (fun i => (μ i.coroot).re * (ν i.coroot).re)

open private rootReflectionGroup_lift from Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof

theorem corootDirection_weyl (w : rootReflectionGroup H) (μ ν : Module.Dual ℂ H) :
    (w.val ν (corootDirection hC (w.val μ))).re = (ν (corootDirection hC μ)).re := by
  let := hC.isLieAbelian
  obtain ⟨E,T,hE,hT,_⟩ := rootReflectionGroup_lift w
  rw [hT, show w.val μ = μ.comp T.toLinearMap from LinearMap.ext (hT μ)]
  exact corootDirection_transport hC hC E T hE μ ν

theorem corootNormSq_weyl (w : rootReflectionGroup H) (μ : Module.Dual ℂ H) :
    corootNormSq hC (w.val μ) = corootNormSq hC μ := corootDirection_weyl hC w μ μ

theorem root_corootDirection_im (μ : Module.Dual ℂ H) (i : ReflectionRoot H) :
    (i.root (corootDirection hC μ)).im = 0 := by
  unfold corootDirection
  rw [map_sum, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨n,hn⟩ := i.exists_int j hC
  simp [hn, Complex.mul_im]

theorem root_corootDirection_re (μ : Module.Dual ℂ H) (i : ReflectionRoot H) :
    (i.root (corootDirection hC μ)).re = (μ i.coroot).re * corootNormSq hC i.root / 2 := by
  have he := corootDirection_weyl hC i.reflection i.root μ
  have hr : i.reflection.val i.root = -i.root := by
    rw [i.reflection_apply, i.two, two_smul]; abel
  rw [hr, i.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, root_corootDirection_im, mul_zero, sub_zero,
    corootDirection_symm, corootDirection_symm hC (-i.root) i.root,
    LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re, Complex.neg_re] at he
  rw [corootDirection_symm, corootNormSq]
  linarith [corootDirection_symm hC μ i.root]

theorem corootNormSq_root_pos (i : ReflectionRoot H) : 0 < corootNormSq hC i.root := by
  let := ReflectionRoot.finite hC
  let := Fintype.ofFinite (ReflectionRoot H)
  rw [corootNormSq_eq]
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨i,Finset.mem_univ _,by rw [i.two]; norm_num⟩

end Langlands.RealReductive.VoganLieResolution
