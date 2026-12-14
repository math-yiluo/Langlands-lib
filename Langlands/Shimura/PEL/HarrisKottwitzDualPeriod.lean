import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Descent on the dual of an isocrystal with a period basis -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

local instance invF {L : Type} [Field L] (σ : L ≃+* L) : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance invF' {L : Type} [Field L] (σ : L ≃+* L) : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv σ.symm

variable {J L S : Type} [Field J] [Field L] [Algebra J L] [AddCommGroup S] [Module L S]
  {σ : L ≃+* L} (F : S ≃ₛₗ[σ.toRingHom] S) (π : S →ₗ[L] S) (r : ℕ)
local notation "V" => Module.Dual L S

/-- The Frobenius on the linear dual, without a Tate twist. -/
def dualF : V →ₛₗ[σ.toRingHom] V where
  toFun f :=
    { toFun := fun x => σ (f (F.symm x))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro a x
        rw [F.symm.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
        change σ (σ.symm a) * _ = a * _
        rw [σ.apply_symm_apply] }
  map_add' := by intro f g; ext x; simp
  map_smul' := by intro a f; ext x; simp

theorem dualF_eval (f : V) (x : S) : dualF F f (F x) = σ (f x) := by
  change σ (f (F.symm (F x))) = _
  rw [F.symm_apply_apply]

theorem dualF_iterate (f : V) (x : S) :
    (dualF F)^[r] f (F^[r] x) = σ^[r] (f x) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', dualF_eval, ih]

theorem dualF_iterate_smul (a : L) (f : V) :
    (dualF F)^[r] (a • f) = σ^[r] a • (dualF F)^[r] f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (dualF F).map_smulₛₗ _ _

theorem dualF_commute (a : S →ₗ[L] S) (ha : Function.Commute F a) (f : V) :
    dualF F (f.comp a) = (dualF F f).comp a := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := F.surjective x
  rw [LinearMap.comp_apply, dualF_eval, ← ha y, dualF_eval]
  rfl

theorem dualF_iterate_commute (a : S →ₗ[L] S) (ha : Function.Commute F a) (f : V) :
    (dualF F)^[r] (f.comp a) = ((dualF F)^[r] f).comp a := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, dualF_commute F a ha,
      Function.iterate_succ_apply']


/-- The functionals on which the iterated dual Frobenius cancels pullback
along the virtual Frobenius. -/
def fixedDual (h : ∀ a : J, σ^[r] (algebraMap J L a) = algebraMap J L a) : Submodule J V where
  carrier := {f | ((dualF F)^[r] f).comp π = f}
  zero_mem' := by
    change ((dualF F)^[r] 0).comp π = 0
    rw [Function.iterate_fixed (map_zero (dualF F)), LinearMap.zero_comp]
  add_mem' {x y} hx hy := by
    change ((dualF F)^[r] (x+y)).comp π = x+y
    have he : (dualF F)^[r] (x+y) = (dualF F)^[r] x + (dualF F)^[r] y := by
      clear h hx hy
      induction r with
      | zero => rfl
      | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [he, LinearMap.add_comp, show ((dualF F)^[r] x).comp π = x from hx,
      show ((dualF F)^[r] y).comp π = y from hy]
  smul_mem' a x hx := by
    change ((dualF F)^[r] (a • x)).comp π = a • x
    rw [← algebraMap_smul L, dualF_iterate_smul, h, LinearMap.smul_comp,
      show ((dualF F)^[r] x).comp π = x from hx]

variable (hJ : ∀ a : J, σ^[r] (algebraMap J L a) = algebraMap J L a)
local notation "D" => fixedDual F π r hJ

theorem dualF_mem (hc : Function.Commute F π) (f : D) : dualF F f.val ∈ D := by
  change ((dualF F)^[r] (dualF F f.val)).comp π = _
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ← dualF_commute F π hc,
    show ((dualF F)^[r] f.val).comp π = f.val from f.property]

theorem comp_mem (a : S →ₗ[L] S) (ha : Function.Commute F a) (hp : Function.Commute π a) (f : D) :
    f.val.comp a ∈ D := by
  change ((dualF F)^[r] (f.val.comp a)).comp π = _
  rw [dualF_iterate_commute F r a ha]
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hp x]
  exact DFunLike.congr_fun (show ((dualF F)^[r] f.val).comp π = f.val from f.property) (a x)

variable {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I L S)
  (hb : ∀ i, F^[r] (b i) = π (b i))

include hb in
omit [Fintype I] [DecidableEq I] in
theorem mem_fixedDual_iff (f : V) : f ∈ D ↔ ∀ i, σ^[r] (f (b i)) = f (b i) := by
  change ((dualF F)^[r] f).comp π = f ↔ _
  have he (i : I) : ((dualF F)^[r] f).comp π (b i) = σ^[r] (f (b i)) := by
    rw [LinearMap.comp_apply, ← hb, dualF_iterate]
  exact ⟨fun h i => (he i).symm.trans (DFunLike.congr_fun h _),
    fun h => b.ext fun i => (he i).trans (h i)⟩

include hb in
theorem dualBasis_mem (i : I) : b.dualBasis i ∈ D := by
  apply (mem_fixedDual_iff F π r hJ b hb _).mpr
  intro j
  rw [b.dualBasis_apply_self]
  split
  · exact Function.iterate_fixed (map_one σ) r
  · exact Function.iterate_fixed (map_zero σ) r

include hb in
theorem span_fixedDual : Submodule.span L (D : Set V) = ⊤ := by
  apply top_unique
  rw [← b.dualBasis.span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.mpr (dualBasis_mem F π r hJ b hb))

variable (hfix : ∀ z, σ^[r] z = z → ∃ a : J, algebraMap J L a = z)

/-- The basis of the descended space obtained by restricting the dual basis. -/
def fixedBasis (hb : ∀ i, F^[r] (b i) = π (b i))
    (hfix : ∀ z, σ^[r] z = z → ∃ a : J, algebraMap J L a = z) : Module.Basis I J D := by
  let w : I → D := fun i => ⟨b.dualBasis i, dualBasis_mem F π r hJ b hb i⟩
  refine Module.Basis.mk (v := w) (LinearIndependent.of_comp (D).subtype
    (b.dualBasis.linearIndependent.restrict_scalars' J)) ?_
  intro x _
  choose a ha using fun i => hfix _ ((mem_fixedDual_iff F π r hJ b hb x.val).mp x.property i)
  have he : x = ∑ i, a i • w i := by
    apply Subtype.ext
    change x.val = (D).subtype (∑ i, a i • w i)
    rw [map_sum, ← b.dualBasis.sum_repr x.val]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← algebraMap_smul L (a i), ha, b.dualBasis_repr]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem fixedBasis_val (i : I) :
    (fixedBasis F π r hJ b hb hfix i).val = b.dualBasis i := by
  unfold fixedBasis
  rw [Module.Basis.mk_apply]

theorem fixedBasis_repr (x : D) (i : I) :
    algebraMap J L ((fixedBasis F π r hJ b hb hfix).repr x i) = x.val (b i) := by
  let B := fixedBasis F π r hJ b hb hfix
  have he : x.val = ∑ j, B.repr x j • (B j).val := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using (congrArg (D).subtype (B.sum_repr x)).symm
  rw [he, LinearMap.sum_apply]
  simp only [B, fixedBasis_val, LinearMap.smul_apply, b.dualBasis_apply_self, Algebra.smul_def, mul_boole,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
