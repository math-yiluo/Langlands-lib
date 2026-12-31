import Langlands.Representation.RealReductive.DiagonalRestriction

/-! # Comparing coroot norms under diagonal restriction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.DiagonalCartan
open Langlands.Algebra.HarishChandra LieModule
variable {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {K : LieSubalgebra ℂ L} {j : Q →ₗ⁅ℂ⁆ L} (P : DiagonalCartan j H K)

/-- Exchange the two factors in the product coordinates. -/
def swap : DiagonalCartan j H K where
  E := P.E.trans (LieEquiv.prodComm ℂ Q Q)
  T := P.T.trans (LinearEquiv.prodComm ℂ H H)
  diag x := by simp [P.diag]
  cartan z := by simp [P.cartan]

/-- Restrict to the first factor of the Cartan. -/
def leftWeight (Λ : Module.Dual ℂ K) : Module.Dual ℂ H :=
  (Λ.comp P.T.symm.toLinearMap).comp (LinearMap.inl ℂ H H)

theorem restrictWeight_add (Λ : Module.Dual ℂ K) :
    P.restrictWeight Λ = P.leftWeight Λ + P.swap.leftWeight Λ := by
  ext x
  change Λ (P.T.symm (x,x)) = Λ (P.T.symm (x,0)) + Λ (P.T.symm (0,x))
  rw [← map_add,← map_add,show (x,(0 : H)) + (0,x) = (x,x) by simp]

private theorem projected {α : Module.Dual ℂ K} {e : L}
    (he : e ∈ LieModule.weightSpace L ⇑α) (z : K) :
    ⁅(P.T z).1.val,(P.E e).1⁆ = α z • (P.E e).1 ∧
    ⁅(P.T z).2.val,(P.E e).2⁆ = α z • (P.E e).2 := by
  have h : ⁅z.val,e⁆ = α z • e := (mem_weightSpace _ _).mp he z
  have h' := congrArg P.E h
  rw [P.E.map_lie, P.cartan, map_smul] at h'
  exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩

private theorem projected_weight {α : Module.Dual ℂ K} {e : L}
    (he : e ∈ LieModule.weightSpace L ⇑α) :
    (P.E e).1 ∈ LieModule.weightSpace Q ⇑(P.leftWeight α) := by
  rw [mem_weightSpace]
  intro x
  have h := (P.projected he (P.T.symm (x,0))).1
  rw [P.T.apply_symm_apply] at h
  exact h

private theorem root_left (i : ReflectionRoot K) {e f : L} (he : e ∈ LieModule.weightSpace L ⇑i.root)
    (hf : f ∈ LieModule.weightSpace L (-⇑i.root)) (hef : ⁅e,f⁆ = i.coroot.val)
    (hne : (P.E e).1 ≠ 0) :
    ∃ r : ReflectionRoot H, r.root = P.leftWeight i.root ∧
      i.coroot = P.T.symm (r.coroot,0) ∧ P.swap.leftWeight i.root = 0 := by
  have heval (z : K) : i.root z = P.leftWeight i.root (P.T z).1 := by
    have h := (P.projected he z).1
    have h' := (mem_weightSpace _ _).mp (P.projected_weight he) (P.T z).1
    exact (smul_left_injective ℂ hne) (h.symm.trans h')
  have htwo : P.leftWeight i.root (P.T i.coroot).1 = 2 := (heval _).symm.trans i.two
  have hz : (P.E e).2 = 0 := by
    let y := (P.T i.coroot).1
    have h := (P.projected he (P.T.symm (y,0))).2
    rw [heval, P.T.apply_symm_apply] at h
    change ⁅(0 : Q),(P.E e).2⁆ = P.leftWeight i.root y • (P.E e).2 at h
    rw [zero_lie,htwo] at h
    exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hb := congrArg P.E hef
  rw [P.E.map_lie,P.cartan] at hb
  have ht : (P.T i.coroot).2 = 0 := by
    have h : ⁅(P.E e).2,(P.E f).2⁆ = (P.T i.coroot).2.val := congrArg Prod.snd hb
    rw [hz,zero_lie] at h
    exact Subtype.ext h.symm
  have hneg : (P.E f).1 ∈ LieModule.weightSpace Q (-⇑(P.leftWeight i.root)) := by
    have h := P.projected_weight (α := -i.root) hf
    exact h
  let r : ReflectionRoot H := ⟨P.leftWeight i.root,(P.T i.coroot).1,htwo,
    (P.E e).1,(P.E f).1,P.projected_weight he,hneg,congrArg Prod.fst hb⟩
  refine ⟨r,rfl,?_,?_⟩
  · apply P.T.injective
    rw [P.T.apply_symm_apply]
    exact Prod.ext rfl ht
  · ext x
    change i.root (P.T.symm (0,x)) = 0
    rw [heval,P.T.apply_symm_apply]
    exact map_zero _

variable [FiniteDimensional ℂ Q] (hH : IsSplitCartan H)

/-- Sum of the two squared norms in product coordinates. -/
def factorNormSq (Λ : Module.Dual ℂ K) : ℝ :=
  corootNormSq hH (P.leftWeight Λ) + corootNormSq hH (P.swap.leftWeight Λ)

theorem factorNormSq_swap (Λ : Module.Dual ℂ K) :
    P.swap.factorNormSq hH Λ = P.factorNormSq hH Λ := add_comm _ _

private theorem factorNormSq_left (i : ReflectionRoot K) (Λ : Module.Dual ℂ K) {e f : L}
    (he : e ∈ LieModule.weightSpace L ⇑i.root) (hf : f ∈ LieModule.weightSpace L (-⇑i.root))
    (hef : ⁅e,f⁆ = i.coroot.val) (hne : (P.E e).1 ≠ 0) :
    P.factorNormSq hH (i.reflection.val Λ) = P.factorNormSq hH Λ := by
  obtain ⟨r,hr,hc,hz⟩ := P.root_left i he hf hef hne
  have hl : P.leftWeight (i.reflection.val Λ) = r.reflection.val (P.leftWeight Λ) := by
    ext x
    rw [i.reflection_apply,r.reflection_apply,hr,hc]
    rfl
  have hr' : P.swap.leftWeight (i.reflection.val Λ) = P.swap.leftWeight Λ := by
    ext x
    have h : i.root (P.T.symm (0,x)) = 0 := LinearMap.congr_fun hz x
    change i.reflection.val Λ (P.T.symm (0,x)) = Λ (P.T.symm (0,x))
    rw [i.reflection_apply,LinearMap.sub_apply,LinearMap.smul_apply,h,smul_zero,sub_zero]
  rw [factorNormSq,hl,hr',corootNormSq_weyl]
  rfl

/-- Every ambient root reflection acts in one of the two factors. -/
theorem factorNormSq_reflection (i : ReflectionRoot K) (Λ : Module.Dual ℂ K) :
    P.factorNormSq hH (i.reflection.val Λ) = P.factorNormSq hH Λ := by
  obtain ⟨e,f,he,hf,hef⟩ := i.bracket
  by_cases h : (P.E e).1 = 0
  · have h' : (P.swap.E e).1 ≠ 0 := by
      intro hz
      have he0 : e = 0 := P.E.injective (show P.E e = P.E 0 by rw [map_zero]; exact Prod.ext h hz)
      have hc : i.coroot = 0 := Subtype.ext (by simpa [he0] using hef.symm)
      exact two_ne_zero (i.two.symm.trans (by simp [hc]))
    rw [← P.factorNormSq_swap, ← P.factorNormSq_swap hH Λ]
    exact P.swap.factorNormSq_left hH i Λ he hf hef h'
  · exact P.factorNormSq_left hH i Λ he hf hef h

theorem factorNormSq_weyl (w : rootReflectionGroup K) (Λ : Module.Dual ℂ K) :
    P.factorNormSq hH (w.val Λ) = P.factorNormSq hH Λ := by
  have hw : w ∈ Subgroup.closure (Set.range (ReflectionRoot.reflection (H := K))) := by
    rw [ReflectionRoot.closure_range]; exact Subgroup.mem_top _
  induction hw using Subgroup.closure_induction generalizing Λ with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    exact P.factorNormSq_reflection hH i Λ
  | one => rfl
  | mul w v _ _ h k => exact (h (v.val Λ)).trans (k Λ)
  | inv w _ h =>
    have ht := h ((w⁻¹).val Λ)
    change P.factorNormSq hH ((w*w⁻¹).val Λ) = _ at ht
    rw [mul_inv_cancel] at ht
    exact ht.symm

theorem restrictWeight_norm_le (Λ : Module.Dual ℂ K) :
    corootNormSq hH (P.restrictWeight Λ) ≤ 2 * P.factorNormSq hH Λ := by
  rw [restrictWeight_add, corootNormSq_add, factorNormSq]
  linarith [corootDirection_le hH (P.leftWeight Λ) (P.swap.leftWeight Λ)]

theorem restrictWeight_norm_eq (Λ : Module.Dual ℂ K) (hh : ∀ i : ReflectionRoot H,
    (Λ (P.T.symm (i.coroot,0))).re = (Λ (P.T.symm (0,i.coroot))).re) :
    corootNormSq hH (P.restrictWeight Λ) = 2 * P.factorNormSq hH Λ := by
  let := ReflectionRoot.finite hH
  let := Fintype.ofFinite (ReflectionRoot H)
  rw [restrictWeight_add,factorNormSq,corootNormSq_eq,corootNormSq_eq,corootNormSq_eq,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (P.leftWeight Λ i.coroot).re = (P.swap.leftWeight Λ i.coroot).re := hh i
  rw [LinearMap.add_apply,Complex.add_re,he]
  ring

/-- If the factor values have equal real parts at the compact coroots, every
Weyl translate has diagonal restriction of at most the original norm. -/
theorem restrictWeight_weyl_le (Λ : Module.Dual ℂ K) (hh : ∀ i : ReflectionRoot H,
    (Λ (P.T.symm (i.coroot,0))).re = (Λ (P.T.symm (0,i.coroot))).re) (w : rootReflectionGroup K) :
    corootNormSq hH (P.restrictWeight (w.val Λ)) ≤ corootNormSq hH (P.restrictWeight Λ) := by
  rw [P.restrictWeight_norm_eq hH Λ hh, ← P.factorNormSq_weyl hH w Λ]
  exact P.restrictWeight_norm_le hH _

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A lowest shifted compact weight is bounded by the diagonal restriction of
the central parameter if the real coroot coordinates of its factors agree. -/
theorem lowest_le [FiniteDimensional ℂ L]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (F : UnitaryForm (π.comp j))
    {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    {B : WeightBasis H} {Y : H} {μ : Module.Dual ℂ H}
    (hK : IsSplitCartan K) (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j)) (hr : IsRealRegular H Y)
    (hm : IsLowestShifted H hH B (π.comp j) Y μ) {Λ : Module.Dual ℂ K}
    (hp : IsHarishChandraParameter K Λ ψ)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      UniversalEnvelopingAlgebra.lift ℂ π z.val v = ψ z • v)
    (hh : ∀ i : ReflectionRoot H,
      (Λ (P.T.symm (i.coroot,0))).re = (Λ (P.T.symm (0,i.coroot))).re) :
    corootNormSq hH μ ≤ corootNormSq hH (P.restrictWeight Λ) := by
  obtain ⟨w,hw⟩ := P.parameter F hH hK hb hy hl hr hm hp hs
  have h := corootDirection_le hH μ (P.restrictWeight (w.val Λ))
  rw [restrictWeight_apply,hw] at h
  exact le_trans (by linarith : corootNormSq hH μ ≤ corootNormSq hH (P.restrictWeight (w.val Λ)))
    (P.restrictWeight_weyl_le hH Λ hh w)

end Langlands.RealReductive.VoganLieResolution.DiagonalCartan
