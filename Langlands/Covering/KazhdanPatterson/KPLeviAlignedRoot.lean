import Langlands.Covering.KazhdanPatterson.KPLeviGeometricComparison

/-! # Simultaneous polynomial roots in a Levi subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open _root_.Algebra _root_.Polynomial JacquetLanglands BaseChange
open scoped Classical

variable {r n : ℕ} {c : ℤ} (B : BlockShape r) {F : Type} [Field F]

/-- A polynomial relation on embedded Levi elements restricts to the same
polynomial relation on every block. -/
theorem levi_aeval_block {x y : B.Levi F} {p : F[X]}
    (hp : aeval (B.leviEmbedding F x).val p = (B.leviEmbedding F y).val)
    (i : Fin B.length) : aeval (x i).val p = (y i).val := by
  let A := fun j : Fin B.length => Matrix (Fin (B.size j)) (Fin (B.size j)) F
  let D : (∀ j, A j) →ₐ[F] Matrix B.Index B.Index F :=
    { Matrix.blockDiagonal'RingHom (fun j => Fin (B.size j)) F with
      commutes' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change Matrix.blockDiagonal' (z • (1 : ∀ j, A j)) = _
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one] }
  let E := Matrix.reindexAlgEquiv F F B.indexEquiv
  let v := fun j => (x j).val
  change aeval (E (D v)) p = E (D (fun j => (y j).val)) at hp
  rw [aeval_algHom_apply, aeval_algHom_apply] at hp
  have he : aeval v p = fun j => (y j).val := Matrix.blockDiagonal'_injective (E.injective hp)
  change aeval (Pi.evalAlgHom F A i v) p = _
  rw [aeval_algHom_apply, he]
  rfl

namespace KPLeviClass

/-- A single polynomial in the ambient power recovers all blocks at once. -/
def IsAligned (n : ℕ) (x : B.Levi F) : Prop :=
  (B.leviEmbedding F x).val ∈ F[((B.leviEmbedding F x) ^ n).val]

theorem IsAligned.translate_const {x : B.Levi F} (hx : IsAligned B n x)
    (a : rootsOfUnity n F) : IsAligned B n (translate B x (fun _ => a)) := by
  unfold IsAligned
  rw [← map_pow, translate_pow, map_pow]
  unfold translate
  rw [map_mul]
  have hs : B.leviEmbedding F (B.blockScalarLevi F fun _ => a.val) = scalar a.val := by
    apply Units.ext
    change (B.blockScalar F (fun _ => a.val)).val = _
    rw [B.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  rw [hs]
  exact mul_mem ((F[((B.leviEmbedding F x) ^ n).val]).algebraMap_mem a.val.val) hx

open Matrix.GeneralLinearGroup (map)

/-- Equality of ambient centralizers holds over every commutative scalar extension. -/
theorem IsAligned.commute_map_iff {x : B.Levi F} (hx : IsAligned B n x)
    {R : Type*} [CommRing R] [Algebra F R] (g : GeneralLinear r R) :
    Commute g (map (algebraMap F R) (B.leviEmbedding F x)) ↔
    Commute g (map (algebraMap F R) ((B.leviEmbedding F x) ^ n)) := by
  refine ⟨fun h => by rw [map_pow]; exact h.pow_right n, fun h => ?_⟩
  let f : Matrix (Fin r) (Fin r) F →ₐ[F] Matrix (Fin r) (Fin r) R :=
    (Algebra.ofId F R).mapMatrix
  have hm : f (B.leviEmbedding F x).val ∈ F[f ((B.leviEmbedding F x) ^ n).val] := by
    rw [← AlgHom.map_adjoin_singleton]
    exact ⟨_, hx, rfl⟩
  exact Units.ext (commute_of_mem_adjoin_singleton_of_commute hm
    (show Commute g.val (f ((B.leviEmbedding F x) ^ n).val) from congrArg Units.val h.eq)).eq

end KPLeviClass

namespace KPPrimaryLevi
open KPLeviClass
variable [CharZero F] [NeZero n]

/-- The blocks can be translated independently to realize a single polynomial
root of the ambient power, even when distinct blocks coalesce under powering. -/
theorem exists_aligned (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi F} (hx : KPPrimaryLevi B x) :
    ∃ a : Fin B.length → rootsOfUnity n F, IsAligned B n (translate B x a) := by
  obtain ⟨w, hw, hm, hc⟩ :=
    ((kpCharpolyPower_iff_gl_pow h1 _).mpr ⟨B.leviEmbedding F x, rfl⟩).exists_root
  rw [← map_pow] at hw hm hc
  have hwL : w ∈ B.leviSubgroup F := by
    apply mem_levi_of_commute_blockScalar B (isUnit_iff_ne_zero.mpr (by norm_num))
    intro a
    exact hc _ (blockScalar_commute_of_mem_levi B ⟨x ^ n, rfl⟩ a)
  obtain ⟨y, rfl⟩ := hwL
  have hy : y ^ n = x ^ n := B.leviEmbedding_injective F (by rw [map_pow, hw])
  rw [adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨p, hp⟩ := hm
  have h (i : Fin B.length) : ∃ a : rootsOfUnity n F, scalar a.val * y i = x i := by
    apply (hx i).scalar_mul_of_polynomial (B.positive i) hζ
    · rw [adjoin_singleton_eq_range_aeval]
      exact ⟨p, levi_aeval_block B (x := x ^ n) (y := y) (p := p) hp i⟩
    · exact congrFun hy i
  choose a ha using h
  have he : KPLeviClass.translate B x a⁻¹ = y := by
    funext i
    change scalar (a i).val⁻¹ * x i = y i
    rw [← ha i, map_inv]
    exact inv_mul_cancel_left _ _
  refine ⟨a⁻¹, ?_⟩
  unfold IsAligned
  rw [he, ← map_pow, hy, adjoin_singleton_eq_range_aeval]
  exact ⟨p, hp⟩

/-- The common scalar is free, so the translating tuple may be normalized
at any chosen block. -/
theorem exists_aligned_relative (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    (i : Fin B.length) :
    ∃ a : relativeRoots B i n F, IsAligned B n (translate B x a.val) := by
  obtain ⟨a, ha⟩ := hx.exists_aligned B hζ h1
  refine ⟨((splitRoots B i).symm a).2, ?_⟩
  have h := ha.translate_const B (a i)⁻¹
  unfold KPLeviClass.translate at h
  rw [← mul_assoc, ← map_mul] at h
  exact h

end KPPrimaryLevi
end Langlands.KazhdanPatterson
