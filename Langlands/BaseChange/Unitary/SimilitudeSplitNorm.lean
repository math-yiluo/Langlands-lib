import Langlands.BaseChange.Unitary.SimilitudeSplitGroup
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.CyclicNormLemma
import Mathlib.LinearAlgebra.Matrix.Unique

/-! # Conjugacy and the split similitude norm -/

noncomputable section

set_option autoImplicit false

open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

/-- Scalar units as general linear units of rank one. -/
def scalarGeneralLinear (S : Type*) [CommRing S] : Sˣ ≃* GeneralLinear 1 S :=
  Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := S)).symm.toMulEquiv

private theorem entrywiseAut_pow_apply {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n k : ℕ) (g : GeneralLinear n E) :
    ((entrywiseAut σ n) ^ k) g = entrywiseAut (σ ^ k) n g := by
  induction k with
  | zero => simp [entrywiseAut_one_apply]
  | succ k ih => rw [pow_succ', pow_succ', MulAut.mul_apply, entrywiseAut_mul_apply, ih]

private theorem cyclicNorm_eq_orderedNorm {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n k : ℕ) (g : GeneralLinear n E) :
    cyclicNorm σ k g = orderedNorm (entrywiseAut σ n) k g := by
  simp only [cyclicNorm, orderedNorm, entrywiseAut_pow_apply]

namespace SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

theorem exists_conj_of_split (γ x : C.G) (hμ : C.multiplier γ = C.multiplier x)
    (h : ∃ k : GeneralLinear n S, MulAut.conj k (P.groupEquiv γ).1 = (P.groupEquiv x).1) :
    ∃ k : C.G, MulAut.conj k γ = x := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨y, hy⟩ := P.groupEquiv.surjective (k, 1)
  refine ⟨y, P.groupEquiv.injective ?_⟩
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hy]
  apply Prod.ext
  · exact hk
  · change 1 * C.multiplier γ * 1⁻¹ = C.multiplier x
    simpa using hμ

include P in
/-- Stable conjugacy of split similitudes is ordinary conjugacy. -/
theorem isStablyConjugate_iff_conj (γ x : C.G) :
    C.IsStablyConjugate γ x ↔ ∃ k : C.G, MulAut.conj k γ = x := by
  constructor
  · rintro ⟨hμ, k, hk⟩
    refine P.exists_conj_of_split γ x hμ ⟨P.ambientProjection k, ?_⟩
    simpa only [MulAut.conj_apply, map_mul, map_inv, groupEquiv_fst] using
      congrArg P.ambientProjection hk
  · rintro ⟨k, rfl⟩
    refine ⟨?_, C.matrixUnit k, ?_⟩
    · simp [MulAut.conj_apply, mul_comm]
    · simp [MulAut.conj_apply]

theorem isRegularSemisimple_fst {F : Type*} [Field F] [TopologicalSpace F]
    {C : SimilitudeModel F n} (P : C.SplitCoefficients) {γ : C.G}
    (hγ : C.IsRegularSemisimple γ) :
    Langlands.JacquetLanglands.IsRegularSemisimple (P.groupEquiv γ).1 := by
  have hne : P.idempotent ≠ 0 := by
    intro h
    have h' := congrArg P.ringEquiv h
    rw [P.ringEquiv_idempotent, map_zero] at h'
    exact (one_ne_zero : (1 : F) ≠ 0) (congrArg Prod.fst h')
  obtain ⟨w, hw⟩ : ∃ w, P.idempotent w ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let f := (Pi.evalRingHom C.unitary.B w).comp C.scalar
  have hf (m : C.M) : m w = f (P.ringEquiv m).1 := by
    have h : P.idempotent * m = P.idempotent * C.scalar (P.ringEquiv m).1 := by
      apply P.ringEquiv.injective
      rw [map_mul, map_mul, P.ringEquiv_idempotent, P.scalar_apply]
      apply Prod.ext <;> simp
    exact mul_left_cancel₀ hw (congrFun h w)
  have hmat : (C.matrixUnit γ).val w = (P.groupEquiv γ).1.val.map f :=
    Matrix.ext fun i j => hf (fun v => (C.matrixUnit γ).val v i j)
  have hs := hγ w
  rw [hmat, Matrix.charpoly_map] at hs
  exact (Polynomial.separable_map f).mp hs

end SimilitudeModel.SplitCoefficients

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

theorem splitGroupEquiv_norm_fst (δ : D.upper.G) :
    ((D.upperSplitCoefficients P).groupEquiv (D.norm δ)).1 =
      cyclicNorm D.generator D.degree ((D.upperSplitCoefficients P).groupEquiv δ).1 := by
  let e := (D.upperSplitCoefficients P).groupEquiv
  let f := (MonoidHom.fst _ _).comp e.toMonoidHom
  have hf (x : D.upper.G) : f (D.action x) = entrywiseAut D.generator n (f x) :=
    congrArg Prod.fst (D.splitGroupEquiv_action P x)
  rw [cyclicNorm_eq_orderedNorm]
  exact orderedNorm_hom f D.action (entrywiseAut D.generator n) hf D.degree δ

theorem isNormOf_iff_split (γ : D.base.G) (δ : D.upper.G) :
    D.IsNormOf γ δ ↔ D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ) ∧
      IsNormAssociated D.generator D.degree
        ((D.upperSplitCoefficients P).groupEquiv δ).1 (P.groupEquiv γ).1 := by
  let P' := D.upperSplitCoefficients P
  have hbase : (P'.groupEquiv (D.baseChange γ)).1 =
      Langlands.BaseChange.baseChange F D.extension.L n (P.groupEquiv γ).1 :=
    congrArg Prod.fst (D.splitGroupEquiv_baseChange P γ)
  have hnorm := D.splitGroupEquiv_norm_fst P δ
  constructor
  · rintro ⟨hμ, h, hh⟩
    refine ⟨hμ, P'.ambientProjection h, ?_⟩
    have he : MulAut.conj (P'.ambientProjection h) (P'.groupEquiv (D.baseChange γ)).1 =
        (P'.groupEquiv (D.norm δ)).1 := by
      simpa only [MulAut.conj_apply, map_mul, map_inv,
        SimilitudeModel.SplitCoefficients.groupEquiv_fst] using congrArg P'.ambientProjection hh
    rw [← hbase, ← hnorm, ← he, MulAut.conj_apply]
    group
  · rintro ⟨hμ, h, hh⟩
    have hμ' : D.upper.multiplier (D.baseChange γ) = D.upper.multiplier (D.norm δ) := by
      rw [D.norm_multiplier, ← hμ]
      rfl
    obtain ⟨g, hg⟩ := P'.exists_conj_of_split (D.baseChange γ) (D.norm δ) hμ' ⟨h, by
      rw [hbase, hnorm, ← hh, MulAut.conj_apply]
      group⟩
    refine ⟨hμ, D.upper.matrixUnit g, ?_⟩
    simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg D.upper.matrixUnit hg

include P in
private theorem cyclicNorm_scalarGeneralLinear (s : D.extension.Lˣ) :
    cyclicNorm D.generator D.degree (scalarGeneralLinear D.extension.L s) =
      Langlands.BaseChange.baseChange F D.extension.L 1 (scalarGeneralLinear F (D.scalarNorm s)) := by
  let σ : MulAut D.extension.Lˣ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
  let e := scalarGeneralLinear D.extension.L
  let g := (D.upperSplitCoefficients P).groupEquiv.symm (1, s)
  have hg : D.upper.multiplier g = s :=
    congrArg Prod.snd ((D.upperSplitCoefficients P).groupEquiv.apply_symm_apply (1, s))
  have h := orderedNorm_hom D.upper.multiplier D.action σ D.action_multiplier D.degree g
  change D.upper.multiplier (D.norm g) = orderedNorm σ D.degree (D.upper.multiplier g) at h
  rw [D.norm_multiplier, hg] at h
  have he (v : D.extension.Lˣ) : e (σ v) = entrywiseAut D.generator 1 (e v) := by
    apply Units.ext
    exact Matrix.ext fun _ _ => rfl
  rw [cyclicNorm_eq_orderedNorm]
  change orderedNorm (entrywiseAut D.generator 1) D.degree (e.toMonoidHom s) = _
  rw [← orderedNorm_hom e.toMonoidHom σ _ he, ← h]
  apply Units.ext
  exact Matrix.ext fun _ _ => rfl

include P in
theorem isNormAssociated_scalarGeneralLinear_iff (s : D.extension.Lˣ) (t : Fˣ) :
    IsNormAssociated D.generator D.degree (scalarGeneralLinear D.extension.L s)
      (scalarGeneralLinear F t) ↔ t = D.scalarNorm s := by
  constructor
  · rintro ⟨h, hh⟩
    rw [D.cyclicNorm_scalarGeneralLinear P] at hh
    have he := congrArg (scalarGeneralLinear D.extension.L).symm hh
    have hmap (z : Fˣ) :
        (scalarGeneralLinear D.extension.L).symm
            (Langlands.BaseChange.baseChange F D.extension.L 1 (scalarGeneralLinear F z)) =
          Units.map (algebraMap F D.extension.L).toMonoidHom z := by
      apply Units.ext
      rfl
    simp only [map_mul, map_inv, hmap] at he
    let : Nontrivial D.extension.L := Module.finrank_pos_iff.mp
      (D.cyclic.2.1.symm ▸ D.cyclic.pos)
    apply Units.map_injective (algebraMap F D.extension.L).injective
    simpa [mul_assoc, mul_comm, mul_left_comm] using he.symm
  · rintro rfl
    exact ⟨1, by simp [D.cyclicNorm_scalarGeneralLinear P]⟩

include P in
/-- The two factor norms determine a single twisted conjugacy class whenever they match. -/
theorem isTwistedConjugate_of_isNormOf {γ : D.base.G} {δ δ' : D.upper.G}
    (hδ : D.IsNormOf γ δ) (hδ' : D.IsNormOf γ δ') :
    IsTwistedConjugate ⊤ D.action.toMonoidHom δ δ' := by
  let e := (D.upperSplitCoefficients P).groupEquiv
  obtain ⟨hμ, x, hx⟩ := (D.isNormOf_iff_split P γ δ).mp hδ
  obtain ⟨hμ', y, hy⟩ := (D.isNormOf_iff_split P γ δ').mp hδ'
  let N := cyclicNorm (n := n) D.generator D.degree
  change x⁻¹ * N (e δ).1 * x = _ at hx
  change y⁻¹ * N (e δ').1 * y = _ at hy
  obtain ⟨a, ha⟩ := (cyclicNormLemma F D.extension.L D.generator D.degree n D.cyclic).2.2
    (e δ).1 (e δ').1 ⟨x * y⁻¹, by
      change (x * y⁻¹)⁻¹ * N (e δ).1 * (x * y⁻¹) = N (e δ').1
      calc
        _ = y * (x⁻¹ * N (e δ).1 * x) * y⁻¹ := by group
        _ = y * (y⁻¹ * N (e δ').1 * y) * y⁻¹ := by rw [hx, hy]
        _ = _ := by group⟩
  let v := scalarGeneralLinear D.extension.L
  obtain ⟨b, hb⟩ := (cyclicNormLemma F D.extension.L D.generator D.degree 1 D.cyclic).2.2
    (v (e δ).2) (v (e δ').2) ⟨1, by
      rw [D.cyclicNorm_scalarGeneralLinear P, D.cyclicNorm_scalarGeneralLinear P,
        SimilitudeModel.SplitCoefficients.groupEquiv_snd,
        SimilitudeModel.SplitCoefficients.groupEquiv_snd, ← hμ, ← hμ']
      simp⟩
  obtain ⟨k, hk⟩ := e.surjective (a, v.symm b)
  refine ⟨k, Subgroup.mem_top _, e.injective ?_⟩
  change e (k⁻¹ * δ * D.action k) = e δ'
  rw [map_mul, map_mul, map_inv, D.splitGroupEquiv_action P k]
  change (e k)⁻¹ * e δ * (e k).map _ _ = e δ'
  rw [hk]
  apply Prod.ext
  · exact ha
  · let σ : MulAut D.extension.Lˣ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
    change (v.symm b)⁻¹ * (e δ).2 * σ (v.symm b) = (e δ').2
    apply v.injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    convert hb using 2
    exact congrArg (entrywiseAut D.generator 1) (v.apply_symm_apply b)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
