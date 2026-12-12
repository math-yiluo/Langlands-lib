import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.CocentreNorm
import Langlands.BaseChange.Unitary.SimilitudeSplitNorm
import Langlands.BaseChange.EllipticNormCriterion

/-! # The norm criterion in split coordinates

Let `D` be an unramified similitude datum whose base coefficient algebra is split, with split
coordinates `P`. The similitude group is then `GL_n(F) × Fˣ` (`P.groupEquiv`). If the cocentre
image of `γ` is a norm, the determinant of the general linear component of `γ` is a norm from
the cyclic algebra `L`, and the multiplier of `γ` is a norm. When the general linear component is
regular elliptic, the general linear norm criterion (`ellipticNormCriterion`) then gives a
norm-preimage of `γ`. -/

noncomputable section

set_option autoImplicit false

open Langlands.BaseChange Langlands.JacquetLanglands

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

/-- The first split coordinate of the determinant is the determinant of the general linear
component. -/
theorem fst_determinant (g : C.G) :
    (P.ringEquiv (C.determinant g : C.M)).1 = ((P.groupEquiv g).1 : Matrix (Fin n) (Fin n) S).det := by
  have h := RingHom.map_det ((RingHom.fst S S).comp P.ringEquiv.toRingHom)
    (C.unitary.matrixCoordinates.symm (C.matrixUnit g).val)
  rw [UnramifiedSimilitudeDatum.determinant_val]
  refine h.trans (congrArg Matrix.det ?_)
  ext i j
  rfl

end SimilitudeModel.SplitCoefficients

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The cyclic norm on the units of `L` is the embedded field norm. -/
theorem orderedNorm_generatorUnits (s : D.extension.Lˣ) :
    orderedNorm (Units.mapEquiv D.generator.toRingEquiv.toMulEquiv) D.degree s =
      Units.map (algebraMap F D.extension.L).toMonoidHom (D.scalarNorm s) := by
  let σ : MulAut D.extension.Lˣ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
  apply Units.ext
  have hp (i : ℕ) (t : D.extension.Lˣ) : ((σ ^ i) t).val = (D.generator ^ i) t.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, AlgEquiv.mul_apply]
      change D.generator (((σ ^ i) t).val) = _
      rw [ih]
  have hn (i : ℕ) (t : D.extension.Lˣ) :
      (orderedNorm σ i t).val = ∏ j ∈ Finset.range i, (D.generator ^ j) t.val := by
    induction i with
    | zero => simp
    | succ i ih => rw [orderedNorm_succ, Finset.prod_range_succ, Units.val_mul, ih, hp]
  rw [hn]
  exact D.cyclic.prod_powers_eq_algebraMap_norm _

variable (P : D.base.SplitCoefficients)

/-- If the cocentre image of `γ` is a norm, the determinant of the general linear component of
`γ` is a norm from `L`. -/
theorem det_mem_range_norm_of_isCocentreNorm [NeZero n] {γ : D.base.G}
    (h : D.IsCocentreNorm (D.base.cocentreProjection γ)) :
    GeneralLinear.determinant (P.groupEquiv γ).1 ∈
      (Units.map (Algebra.norm F : D.extension.L →* F)).range := by
  obtain ⟨y, hdet, -⟩ := h
  let P' := D.upperSplitCoefficients P
  let f : D.upper.Mˣ →* D.extension.Lˣ :=
    Units.map ((RingHom.fst _ _).comp P'.ringEquiv.toRingHom).toMonoidHom
  have hf (m : D.upper.Mˣ) : f (Units.mapEquiv D.coefficientAction.toMulEquiv m) =
      Units.mapEquiv D.generator.toRingEquiv.toMulEquiv (f m) := by
    apply Units.ext
    change (P'.ringEquiv (D.coefficientAction m.val)).1 = D.generator (P'.ringEquiv m.val).1
    rw [upperSplitCoefficients_action]
    rfl
  refine ⟨f y.val.1, ?_⟩
  have h1 := congrArg f hdet
  rw [orderedNorm_hom f _ _ hf, orderedNorm_generatorUnits] at h1
  have h2 : (algebraMap F D.extension.L) (GeneralLinear.determinant (P.groupEquiv γ).1 : F) =
      algebraMap F D.extension.L (D.scalarNorm (f y.val.1) : F) := by
    have h3 := congrArg Units.val h1
    change (P'.ringEquiv (D.coefficientExtend (D.base.determinant γ : D.base.M))).1 = _ at h3
    rw [upperSplitCoefficients_extend] at h3
    change algebraMap F D.extension.L (P.ringEquiv (D.base.determinant γ : D.base.M)).1 = _ at h3
    rw [P.fst_determinant] at h3
    exact h3
  have : Nontrivial D.extension.L :=
    Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
  apply Units.ext
  exact ((algebraMap F D.extension.L).injective h2).symm

/-- **The split norm criterion for a regular elliptic general linear component.** If the
general linear component of `γ` is regular elliptic and the cocentre image of `γ` is a norm,
`γ` is a norm. -/
theorem exists_isNormOf_of_isCocentreNorm_split [NeZero n] {γ : D.base.G}
    (hell : IsRegularElliptic (P.groupEquiv γ).1)
    (h : D.IsCocentreNorm (D.base.cocentreProjection γ)) :
    ∃ δ : D.upper.G, D.IsNormOf γ δ := by
  have hdet := D.det_mem_range_norm_of_isCocentreNorm P h
  obtain ⟨y, -, hmul⟩ := h
  have hnorm := (ellipticNormCriterion F D.extension.L D.generator D.degree n D.cyclic
    (P.groupEquiv γ).1 hell).mpr hdet
  obtain ⟨δ₁, hδ₁⟩ := hnorm
  let P' := D.upperSplitCoefficients P
  refine ⟨P'.groupEquiv.symm (δ₁, y.val.2), ?_⟩
  rw [D.isNormOf_iff_split P]
  have hδ := P'.groupEquiv.apply_symm_apply (δ₁, y.val.2)
  refine ⟨?_, ?_⟩
  · have hν : D.upper.multiplier (P'.groupEquiv.symm (δ₁, y.val.2)) = y.val.2 :=
      congrArg Prod.snd hδ
    rw [hν]
    exact hmul
  · rw [hδ]
    exact hδ₁

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
