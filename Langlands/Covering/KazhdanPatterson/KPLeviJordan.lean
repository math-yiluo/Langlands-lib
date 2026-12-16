import Langlands.Covering.KazhdanPatterson.KPLeviAlignedRoot
import Langlands.LinearAlgebra.MatrixSemisimpleDirections
import Mathlib.RingTheory.Polynomial.Nilpotent

/-! # Semisimple parts of polynomial roots -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open _root_.Algebra _root_.Polynomial
open scoped Classical

variable {r n : ℕ} {F : Type} [Field F]
section Perfect
variable [PerfectField F]

/-- Polynomial evaluation commutes with taking the semisimple part. -/
theorem matrixSemisimplePart_aeval (x : Matrix (Fin r) (Fin r) F) (p : F[X]) :
    matrixSemisimplePart (aeval x p) = aeval (matrixSemisimplePart x) p := by
  let T := F[x]
  let u : T := ⟨x, self_mem_adjoin_singleton F x⟩
  let v : T := ⟨matrixSemisimplePart x, matrixSemisimplePart_mem_adjoin x⟩
  have hn : IsNilpotent (u - v) := by
    obtain ⟨m, hm⟩ := isNilpotent_sub_matrixSemisimplePart x
    exact ⟨m, Subtype.ext (by rw [Subalgebra.coe_pow]; exact hm)⟩
  apply matrixSemisimplePart_eq_of_commute
  · have h := (Commute.all (aeval u p) (aeval v p)).map T.val
    rw [← aeval_algHom_apply, ← aeval_algHom_apply] at h
    exact h
  · rw [← aeval_algHom_apply]
    exact (matrixSemisimplePart_isSemisimple x).aeval p
  · have h := (isNilpotent_aeval_sub_of_isNilpotent_sub p hn).map T.val
    rw [map_sub, ← aeval_algHom_apply, ← aeval_algHom_apply] at h
    exact h

/-- The semisimple factor in the multiplicative Jordan decomposition. -/
def kpSemisimplePart (x : GeneralLinear r F) : GeneralLinear r F :=
  (show IsUnit (matrixSemisimplePart x.val) from by
    have hc : Commute x.val (matrixSemisimplePart x.val) :=
      commute_of_mem_adjoin_self (matrixSemisimplePart_mem_adjoin x.val)
    have h := (isNilpotent_sub_matrixSemisimplePart x.val).neg.isUnit_add_right_of_commute
      x.isUnit ((Commute.refl x.val).sub_left hc.symm).neg_left
    rwa [neg_sub, sub_add_cancel] at h).unit

theorem kpSemisimplePart_val (x : GeneralLinear r F) :
    (kpSemisimplePart x).val = matrixSemisimplePart x.val := rfl

theorem kpSemisimplePart_pow (x : GeneralLinear r F) (n : ℕ) :
    kpSemisimplePart (x ^ n) = kpSemisimplePart x ^ n := by
  apply Units.ext
  rw [kpSemisimplePart_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, kpSemisimplePart_val]
  simpa only [map_pow, aeval_X] using matrixSemisimplePart_aeval x.val (X ^ n)

theorem kpSemisimplePart_scalar (x : GeneralLinear r F) (a : Fˣ) :
    kpSemisimplePart (scalar a * x) = scalar a * kpSemisimplePart x := by
  apply Units.ext
  have h := matrixSemisimplePart_aeval x.val (C a.val * X)
  rw [map_mul, aeval_C, aeval_X, map_mul, aeval_C, aeval_X] at h
  exact h

theorem KPPrimary.semisimple {x : GeneralLinear r F} (hx : KPPrimary x) :
    KPPrimary (kpSemisimplePart x) := hx.of_mem (matrixSemisimplePart_mem_adjoin x.val)

variable (B : BlockShape r)

/-- Semisimple part in the ordered product of the general linear groups. -/
def kpLeviSemisimple (x : B.Levi F) : B.Levi F := fun i => kpSemisimplePart (x i)

theorem kpLeviSemisimple_translate (x : B.Levi F) (a : Fin B.length → rootsOfUnity n F) :
    kpLeviSemisimple B (KPLeviClass.translate B x a) =
      KPLeviClass.translate B (kpLeviSemisimple B x) a :=
  funext fun i => kpSemisimplePart_scalar (x i) (a i).val

omit [PerfectField F] in
theorem levi_aeval_of_block {x y : B.Levi F} {p : F[X]}
    (hp : ∀ i, aeval (x i).val p = (y i).val) :
    aeval (B.leviEmbedding F x).val p = (B.leviEmbedding F y).val := by
  let A := fun j : Fin B.length => Matrix (Fin (B.size j)) (Fin (B.size j)) F
  let D : (∀ j, A j) →ₐ[F] Matrix B.Index B.Index F :=
    { Matrix.blockDiagonal'RingHom (fun j => Fin (B.size j)) F with
      commutes' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change Matrix.blockDiagonal' (z • (1 : ∀ j, A j)) = _
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one] }
  let E := Matrix.reindexAlgEquiv F F B.indexEquiv
  let v := fun j => (x j).val
  have he : aeval v p = fun j => (y j).val := by
    funext j
    change Pi.evalAlgHom F A j (aeval v p) = _
    rw [← aeval_algHom_apply]
    exact hp j
  change aeval (E (D v)) p = E (D (fun j => (y j).val))
  rw [aeval_algHom_apply, aeval_algHom_apply, he]

/-- The same recovery polynomial works on the semisimple parts of all blocks. -/
theorem KPLeviClass.IsAligned.semisimple {x : B.Levi F} (hx : KPLeviClass.IsAligned B n x) :
    KPLeviClass.IsAligned B n (kpLeviSemisimple B x) := by
  unfold KPLeviClass.IsAligned at *
  rw [← map_pow, adjoin_singleton_eq_range_aeval] at hx ⊢
  obtain ⟨p, hp⟩ := hx
  refine ⟨p, levi_aeval_of_block B (x := kpLeviSemisimple B x ^ n) (y := kpLeviSemisimple B x)
    (p := p) fun i => ?_⟩
  have he := levi_aeval_block B (x := x ^ n) (y := x) (p := p) hp i
  change aeval (kpSemisimplePart (x i) ^ n).val p = (kpSemisimplePart (x i)).val
  rw [← kpSemisimplePart_pow, kpSemisimplePart_val, ← matrixSemisimplePart_aeval]
  exact congrArg matrixSemisimplePart he

end Perfect

namespace KPPrimaryLevi
open KPLeviClass
variable (B : BlockShape r) {c : ℤ} [CharZero F] [NeZero n]

/-- A single relative translation gives both ambient centralizer comparisons
by `IsAligned.commute_map_iff`. -/
theorem exists_aligned_jordan (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    (i : Fin B.length) :
    ∃ a : relativeRoots B i n F, IsAligned B n (translate B x a.val) ∧
      IsAligned B n (translate B (kpLeviSemisimple B x) a.val) := by
  obtain ⟨a, ha⟩ := hx.exists_aligned_relative B hζ h1 i
  exact ⟨a, ha, kpLeviSemisimple_translate B x a.val ▸ ha.semisimple B⟩

/-- Within the Levi the semisimple centralizers already agree before translation. -/
theorem commute_semisimple_pow_iff (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (g : B.Levi F) :
    Commute g (kpLeviSemisimple B x ^ n) ↔ Commute g (kpLeviSemisimple B x) := by
  refine ⟨fun h => ?_, fun h => h.pow_right n⟩
  exact funext fun i => ((hx i).semisimple.commute_of_commute_pow (B.positive i)
    hζ (h1.block B i) (y := g i) (congrFun h.eq i)).eq

end KPPrimaryLevi
end Langlands.KazhdanPatterson
