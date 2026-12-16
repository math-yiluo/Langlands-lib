import Langlands.Covering.KazhdanPatterson.KPPrimaryLeviFiber
import Langlands.Algebra.UnitConjugacyDescent
import Mathlib.RingTheory.MatrixAlgebra

/-! # Local classes of rational Levi elements and the power map -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open scoped Classical TensorProduct
open Matrix.GeneralLinearGroup (map)

variable {F : Type*} [Field F] {r n : ℕ} {c : ℤ}

theorem kp_isConj_map_iff [Infinite F] (L : Type*) [Field L] [Algebra F L]
    (x y : GeneralLinear r F) :
    IsConj (map (algebraMap F L) x) (map (algebraMap F L) y) ↔ IsConj x y := by
  refine ⟨fun h => ?_, (map (algebraMap F L)).map_isConj⟩
  apply isConj_of_isConj_tensorProduct (k := F) (L := L)
  let e := matrixEquivTensor (Fin r) F L
  have he (z : GeneralLinear r F) :
      Units.map e.toMonoidHom (map (algebraMap F L) z) =
        Units.map (Algebra.TensorProduct.includeRight : Matrix (Fin r) (Fin r) F →ₐ[F]
          L ⊗[F] Matrix (Fin r) (Fin r) F).toMonoidHom z := by
    apply Units.ext
    change e (z.val.map (algebraMap F L)) = 1 ⊗ₜ[F] z.val
    apply e.symm.injective
    rw [e.symm_apply_apply, show e.symm (1 ⊗ₜ[F] z.val) = _ from
      matrixEquivTensor_apply_symm _ _ _ 1 z.val, one_smul]
  rw [← he, ← he]
  exact (Units.map e.toMonoidHom).map_isConj h

variable (B : BlockShape r) {ι : Type*} (L : ι → Type*) [∀ v, Field (L v)] [∀ v, Algebra F (L v)]

namespace KPLeviClass

/-- The tuple of local conjugacy classes of a rational Levi element. -/
def localClasses (x : B.Levi F) : ∀ v, KPLeviClass B (L v) :=
  fun v i => ConjClasses.mk (map (algebraMap F (L v)) (x i))

theorem localClasses_eq_iff [Infinite F] [Nonempty ι] (x y : B.Levi F) :
    localClasses B L x = localClasses B L y ↔ mk B x = mk B y := by
  constructor
  · intro h
    obtain ⟨v⟩ := ‹Nonempty ι›
    exact funext fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr
      ((kp_isConj_map_iff (L v) (x i) (y i)).mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun (congrFun h v) i)))
  · intro h
    exact funext fun v => funext fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr
      ((map (algebraMap F (L v))).map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun h i)))

/-- Simultaneous local classes represented by rational elements. -/
def localRange := Set.range (localClasses (F := F) B L)

def localMk (x : B.Levi F) : localRange (F := F) B L := ⟨_, x, rfl⟩

theorem localMk_surjective : Function.Surjective (localMk B L (F := F)) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

variable [Infinite F] [Nonempty ι]

theorem localMk_eq_iff (x y : B.Levi F) : localMk B L x = localMk B L y ↔ mk B x = mk B y :=
  Subtype.ext_iff.trans (localClasses_eq_iff B L x y)

def localEquiv : KPLeviClass B F ≃ localRange (F := F) B L where
  toFun D := localMk B L ((mk_surjective B D).choose)
  invFun D := mk B ((localMk_surjective B L D).choose)
  left_inv D := ((localMk_eq_iff B L _ _).mp (localMk_surjective B L
    (localMk B L (mk_surjective B D).choose)).choose_spec).trans (mk_surjective B D).choose_spec
  right_inv D := ((localMk_eq_iff B L _ _).mpr (mk_surjective B
    (mk B (localMk_surjective B L D).choose)).choose_spec).trans (localMk_surjective B L D).choose_spec

@[simp] theorem localEquiv_mk (x : B.Levi F) : localEquiv B L (mk B x) = localMk B L x :=
  (localMk_eq_iff B L _ _).mpr (mk_surjective B (mk B x)).choose_spec

end KPLeviClass

/-- Local conjugacy of two primary powers gives a unique rational block scalar
working at all the places simultaneously. -/
theorem KPPrimaryLevi.localClasses_pow_eq_iff [CharZero F] [NeZero n] [Nonempty ι]
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    {x y : B.Levi F} (hx : KPPrimaryLevi B x) (hy : KPPrimaryLevi B y) :
    KPLeviClass.localClasses B L (y ^ n) = KPLeviClass.localClasses B L (x ^ n) ↔
      ∃! a : Fin B.length → rootsOfUnity n F, KPLeviClass.localClasses B L y =
        KPLeviClass.localClasses B L (B.blockScalarLevi F (fun i => (a i).val) * x) := by
  simp only [KPLeviClass.localClasses_eq_iff]
  constructor
  · intro h
    have ha (i : Fin B.length) := ((hx i).isConj_pow_iff (B.positive i) hζ (h1.block B i)
      (hy i)).mp (ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun h i))
    choose a ha using ha
    have he := fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr (ha i)
    refine ⟨a, funext he, fun b hb => funext fun i => ?_⟩
    exact (hx i).rootScalar_injective (B.positive i) hζ (h1.block B i)
      (Subtype.ext ((congrFun hb i).symm.trans (he i)))
  · rintro ⟨a, ha, -⟩
    exact funext fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr
      (((hx i).isConj_pow_iff (B.positive i) hζ (h1.block B i) (hy i)).mpr
        ⟨a i, ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun ha i)⟩)

namespace KPTraceCoverData
open KPLeviClass
attribute [local instance] trivialCoefficientAction

/-- Regroup a sum indexed by the local classes occurring on the rational Levi. -/
theorem hasSum_localClasses_of_power {K : Type} [Field K] [NumberField K]
    [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
    [Nonempty ι] [∀ v, Algebra K (L v)] (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (f g : localRange (F := K) B L → ℂ) {z : ℂ} (hf : HasSum f z)
    (hs : ∀ x, f (localMk B L x) ≠ 0 → KPPrimaryLevi B x)
    (ht : ∀ y, g (localMk B L y) ≠ 0 → KPPrimaryLevi B y ∧ C.goodLevi B y)
    (hm : ∀ x : B.Levi K, KPPrimaryLevi B x →
      ∑' a : Fin B.length → rootsOfUnity n K,
        f (localMk B L (B.blockScalarLevi K (fun i => (a i).val) * x)) =
        g (localMk B L (x ^ n))) : HasSum g z := by
  let e := localEquiv (F := K) B L
  apply e.hasSum_iff.mp
  apply C.hasSum_primaryLevi_of_power B hr h1 (fun D => f (e D)) _ (e.hasSum_iff.mpr hf)
  · simpa only [e, localEquiv_mk] using hs
  · simpa only [e, Function.comp_apply, localEquiv_mk] using ht
  · simpa only [e, Function.comp_apply, localEquiv_mk] using hm

end KPTraceCoverData
end Langlands.KazhdanPatterson
