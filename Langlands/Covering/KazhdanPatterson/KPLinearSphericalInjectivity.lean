import Langlands.Covering.KazhdanPatterson.KPSphericalLattice
import Langlands.Covering.KazhdanPatterson.KPSphericalEigenvalue
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalModel
import Langlands.Covering.KazhdanPatterson.KPSphericalCartan
import Langlands.Group.GL.IwasawaCartanComparison

/-! # Injectivity of spherical eigenvalues in the linear model -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.PositiveSpherical
  GeneralLinear.IwasawaCartan GeneralLinear.CartanQuotient Conductor Multiplicative Finset

variable {m : ℕ}
local notation "L" => Fin (m + 1) → ℤ
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

namespace SphericalLattice

theorem degree_normalize (b : L) : degree (normalize b) = degree b := by
  unfold degree
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [normalize]

private theorem tailSum_injective : Function.Injective (tailSum (m := m)) := by
  intro b d h
  ext i
  let S := univ.filter (fun a => i ≤ a)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have ht : ∑ a ∈ S.erase i, b a = ∑ a ∈ S.erase i, d a := by
    by_cases hlt : i.val + 1 < m + 1
    · let j : Fin (m + 1) := ⟨i.val + 1, hlt⟩
      have he : S.erase i = univ.filter (fun a => j ≤ a) := by
        ext a
        simp only [S, mem_erase, mem_filter, mem_univ, true_and]
        simp only [Fin.le_def, j]
        omega
      rw [he]
      exact congrFun h j
    · have he : S.erase i = ∅ := by
        ext a
        simp only [S, mem_erase, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        omega
      rw [he, sum_empty, sum_empty]
  have he : ∑ a ∈ S, b a = ∑ a ∈ S, d a := congrFun h i
  rw [← add_sum_erase S b hi, ← add_sum_erase S d hi, ht] at he
  exact add_right_cancel he

theorem eq_of_degree_ge {b d : L} (hle : ∀ i, tailSum d i ≤ tailSum b i)
    (hs : ∑ i, b i = ∑ i, d i) (hd : degree d ≤ degree b) : b = d := by
  rw [degree_eq, degree_eq, hs] at hd
  have he : ∑ i, tailSum d i = ∑ i, tailSum b i :=
    le_antisymm (sum_le_sum fun i _ => hle i) (by linarith)
  exact tailSum_injective (funext fun i =>
    ((sum_eq_sum_iff_of_le fun i _ => hle i).mp he i (mem_univ _)).symm)

end SphericalLattice

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (χ : Fˣ →* ℂˣ)
  (hχ : ∀ a : Fˣ, GeneralLinear.scalar a ∈ maximalCompact F m → χ a = 1)

local notation "M" => linearSphericalModel (isUniformizingElement_of_ord_eq_one hπ) χ hχ
local notation "K" => MonoidHom.range (CoverSphericalModel.κ M)
local notation "G" => GeneralLinear (m + 1) F
local notation "Q" => GeneralLinear (m + 1) F ⧸ (K ⊔ MonoidHom.range (CoverSphericalModel.ζ M))

/-- The linear spherical transform, indexed by characters with fixed scalar restriction. -/
def linearSphericalTransform (φ : G → ℂ) (ω : {ω : X // ω (ofAdd 1) = χ π}) : ℂ :=
  (M).sphericalEigenvalue ω.val φ

theorem linearSphericalVector_eq (ω : X) (hω : ω (ofAdd 1) = χ π) (g : G) :
    (M).sphericalVector ω g = (ω (ofAdd (iwasawaExponent hπ g)) : ℂ) := by
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent (isUniformizingElement_of_ord_eq_one hπ) g
  have he := (M).sphericalVector_apply ω hω ⟨u, hu⟩ (ofAdd (iwasawaExponent hπ g)) 1 ⟨k, hk⟩
  rw [map_one, mul_one, map_one, one_mul] at he
  change (M).sphericalVector ω (u * torus π (iwasawaExponent hπ g) * k) = _ at he
  rwa [← hg] at he

private theorem linearSpherical_rep {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K (M).ζ χ φ) (x : Q) (hx : φ x.out ≠ 0) :
    ∃ (d : SphericalDominantExponents m) (k : maximalCompact F m),
      (QuotientGroup.mk (k.val * torus π d.val) : Q) = x ∧ φ (torus π d.val) ≠ 0 := by
  obtain ⟨d, _, ⟨k, rfl⟩, l, hl, c, he⟩ := (M).exists_dominant_sphericalCell hφ hx
  change x.out = k.val * torus π d.val * (M).ζ c * l at he
  refine ⟨d, k, ?_, ?_⟩
  · rw [← QuotientGroup.out_eq' x, he, mul_assoc (k.val * _)]
    symm
    apply QuotientGroup.mk_mul_of_mem
    exact (K ⊔ (M).ζ.range).mul_mem
      ((le_sup_right : (M).ζ.range ≤ K ⊔ (M).ζ.range) ⟨c, rfl⟩)
      ((le_sup_left : K ≤ K ⊔ (M).ζ.range) hl)
  · intro h
    apply hx
    rw [he, hφ.right_mul _ hl, ← (M).ζ_comm, hφ.2.1, hφ.left_mul _ (show k.val ∈ K from ⟨k, rfl⟩),
      h, mul_zero]

private theorem linearSpherical_term {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K (M).ζ χ φ) (x : Q) (ω : X) (hω : ω (ofAdd 1) = χ π)
    (k : maximalCompact F m) (d : L) (hx : (QuotientGroup.mk (k.val * torus π d) : Q) = x) :
    φ x.out * (M).sphericalVector ω x.out =
      φ (torus π d) * (ω (ofAdd (iwasawaExponent hπ (k.val * torus π d))) : ℂ) := by
  have he := sphericalSummand_eq_of_mk_eq K (M).ζ_comm hφ
    ((M).isRightSpherical_sphericalVector ω hω) 1 ((QuotientGroup.out_eq' x).trans hx.symm)
  rw [one_mul, one_mul, hφ.left_mul _ (show k.val ∈ K from ⟨k, rfl⟩),
    linearSphericalVector_eq hπ χ hχ ω hω (k.val * _)] at he
  exact he

open SphericalLattice

private theorem linearSpherical_top {d : SphericalDominantExponents m} (k : maximalCompact F m)
    {t : L} (hle : degree d.val ≤ degree t)
    (he : SphericalLattice.normalize (iwasawaExponent hπ (k.val * torus π d.val)) = t) :
    iwasawaExponent hπ (k.val * torus π d.val) = t ∧ d.val = t := by
  have hd : degree d.val ≤ degree (iwasawaExponent hπ (k.val * torus π d.val)) := by
    rwa [← degree_normalize (iwasawaExponent _ _), he]
  have ht := tailSum_le_tailSum_iwasawaExponent hπ k.property (one_mem (maximalCompact F m)) d.property.1
  have hs := sum_iwasawaExponent hπ k.property (one_mem (maximalCompact F m)) d.val
  rw [mul_one] at ht hs
  have hb := eq_of_degree_ge ht hs hd
  rw [hb, normalize_of_last_zero d.property.2] at he
  exact ⟨hb.trans he, he⟩

variable (hc : IsCompact (maximalCompact F m : Set (GeneralLinear (m + 1) F)))

include hc in
/-- The fixed-central-character spherical transform has trivial kernel. -/
theorem linearSphericalTransform_eq_zero {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K (M).ζ χ φ)
    (h : ∀ ω : X, ω (ofAdd 1) = χ π → (M).sphericalEigenvalue ω φ = 0) : φ = 0 := by
  classical
  have hk : K = maximalCompact F m := Subgroup.range_subtype _
  have hfin := finite_support_on_quotient K (hk.symm ▸ hc) (hk.symm ▸ isOpen_maximalCompact m) hφ
  let s := hfin.toFinset
  have hs (x : Q) : x ∈ s ↔ φ x.out ≠ 0 := Set.Finite.mem_toFinset hfin
  let z : X := withCenter (χ π) 1
  have hz : z (ofAdd 1) = χ π := withCenter_one _ _
  by_contra hn
  have hne : s.Nonempty := by
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hn
    change φ g ≠ 0 at hg
    let x : Q := QuotientGroup.mk g
    refine ⟨x, (hs x).2 fun he => ?_⟩
    have heq := sphericalSummand_eq_of_mk_eq K (M).ζ_comm hφ
      ((M).isRightSpherical_sphericalVector z hz) 1 (show (QuotientGroup.mk x.out : Q) =
        QuotientGroup.mk g from QuotientGroup.out_eq' x)
    rw [he, zero_mul, one_mul, linearSphericalVector_eq hπ χ hχ z hz g] at heq
    exact mul_ne_zero hg (Units.ne_zero _) heq.symm
  let : Nonempty (SphericalDominantExponents m) := ⟨⟨0, antitone_const, rfl⟩⟩
  choose! d k hrep hd using fun x hx => linearSpherical_rep hπ χ hχ hφ x ((hs x).1 hx)
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image (fun x => degree (d x).val) hne
  let t := (d y).val
  let q : Q := QuotientGroup.mk (torus π t)
  have hq : q ∈ s := by
    apply (hs q).2
    intro he
    have heq := linearSpherical_term hπ χ hχ hφ q z hz 1 t (by simp [q])
    rw [he, zero_mul] at heq
    exact mul_ne_zero (hd y hy) (Units.ne_zero _) heq.symm
  let b := fun x => if x = q then t else iwasawaExponent hπ ((k x).val * torus π (d x).val)
  let c := fun x => if x = q then φ (torus π t) else φ (torus π (d x).val)
  have hsum (ω : X) (hω : ω (ofAdd 1) = χ π) :
      ∑ x ∈ s, c x * (ω (ofAdd (b x)) : ℂ) = 0 := by
    rw [← h ω hω, CoverSphericalModel.sphericalEigenvalue_eq_finsum,
      finsum_eq_sum_of_support_subset _ (s := s)]
    · refine sum_congr rfl fun x hx => ?_
      by_cases he : x = q
      · subst x
        simpa [b, c, iwasawaExponent_torus] using
          (linearSpherical_term hπ χ hχ hφ q ω hω 1 t (by simp [q])).symm
      · simpa only [c, b, ite_eq_right he] using
          (linearSpherical_term hπ χ hχ hφ x ω hω (k x) (d x).val (hrep x hx)).symm
    · intro x hx
      exact (hs x).2 fun he => hx (by simp [he])
  let A := s.filter (fun x => SphericalLattice.normalize (b x) = t)
  have ht : t (Fin.last m) = 0 := (d y).property.2
  have hA : A.Nonempty := ⟨q, mem_filter.mpr ⟨hq, by simp [b, normalize_of_last_zero ht]⟩⟩
  have hzero := sum_fiber_eq_zero s b c (χ π) hsum t
  have hconst : ∑ x ∈ A, c x * (((χ π) ^ b x (Fin.last m) : ℂˣ) : ℂ) =
      ∑ _x ∈ A, φ (torus π t) := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxs, he⟩ := mem_filter.mp hx
    by_cases heq : x = q
    · simp [c, b, heq, ht]
    · simp only [b, ite_eq_right heq] at he
      obtain ⟨hb, hd'⟩ := linearSpherical_top hπ (d := d x) (k x) (hmax x hxs) he
      simp only [c, b, ite_eq_right heq]
      rw [hb, hd', (d y).property.2, zpow_zero, Units.val_one, mul_one]
  rw [hconst, sum_const, nsmul_eq_mul] at hzero
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne') (hd y hy) hzero

include hc in
theorem linearSphericalTransform_injOn :
    Set.InjOn (linearSphericalTransform hπ χ hχ)
      (sphericalHeckeSubmodule K (M).ζ χ : Set (G → ℂ)) := by
  intro φ hφ ψ hψ h
  have hk : K = maximalCompact F m := Subgroup.range_subtype _
  have hc' : IsCompact (K : Set (G)) := hk.symm ▸ hc
  have ho : IsOpen (K : Set (G)) := hk.symm ▸ isOpen_maximalCompact m
  let S := sphericalHeckeSubmodule K (M).ζ χ
  apply sub_eq_zero.mp
  apply linearSphericalTransform_eq_zero hπ χ hχ hc (S.sub_mem hφ hψ)
  intro ω hω
  have he : (M).sphericalEigenvalue ω φ = (M).sphericalEigenvalue ω ψ := congrFun h ⟨ω, hω⟩
  rw [sub_eq_add_neg, (M).sphericalEigenvalue_add ω hc' ho hφ (S.neg_mem hψ), he,
    ← neg_one_smul ℂ ψ, (M).sphericalEigenvalue_smul, neg_one_mul, add_neg_cancel]

include hc in
theorem linearSphericalConvolution_comm {φ ψ : G → ℂ}
    (hφ : IsSphericalHeckeFunction K (M).ζ χ φ) (hψ : IsSphericalHeckeFunction K (M).ζ χ ψ) :
    sphericalConvolution K (M).ζ φ ψ = sphericalConvolution K (M).ζ ψ φ := by
  have hk : K = maximalCompact F m := Subgroup.range_subtype _
  have hc' : IsCompact (K : Set (G)) := hk.symm ▸ hc
  have ho : IsOpen (K : Set (G)) := hk.symm ▸ isOpen_maximalCompact m
  apply linearSphericalTransform_injOn hπ χ hχ hc
    (sphericalConvolution_mem K (M).ζ_comm hc' ho hφ hψ)
    (sphericalConvolution_mem K (M).ζ_comm hc' ho hψ hφ)
  funext ω
  unfold linearSphericalTransform
  rw [(M).sphericalEigenvalue_convolution ω.val ω.property hc' ho hφ hψ,
    (M).sphericalEigenvalue_convolution ω.val ω.property hc' ho hψ hφ, mul_comm]

end Langlands.KazhdanPatterson
