import Langlands.Covering.KazhdanPatterson.CorootDefectConjugation
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter

/-! # Rank-one Bruhat identities for the canonical root lifts -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective sectionMap
  projection_sectionMap)

attribute [local instance] trivialCoefficientAction

section SpecialLinear

variable {m : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin m) F} (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include he hc hk in
theorem transvectionPowerLift_add {i j : Fin m} (hij : i ≠ j) (a b : F) :
    transvectionPowerLift e hq hij (a + b) =
      transvectionPowerLift e hq hij a * transvectionPowerLift e hq hij b :=
  (transvectionPowerHom e hq hc hk he hij).map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

include he hc hk in
theorem transvectionPowerLift_zero {i j : Fin m} (hij : i ≠ j) :
    transvectionPowerLift e hq hij 0 = 1 :=
  (transvectionPowerHom e hq hc hk he hij).map_one

include he hc hk in
theorem transvectionPowerLift_neg {i j : Fin m} (hij : i ≠ j) (a : F) :
    transvectionPowerLift e hq hij (-a) = (transvectionPowerLift e hq hij a)⁻¹ :=
  (transvectionPowerHom e hq hc hk he hij).map_inv (Multiplicative.ofAdd a)

include he hc hk in
/-- The opposite root element with a unit parameter `c` is the Weyl lift with parameter `-c⁻¹`
between two root elements with parameter `c⁻¹`. -/
theorem transvectionPowerLift_symm_eq {i j : Fin m} (hij : i ≠ j) (c : Fˣ) :
    transvectionPowerLift e hq hij.symm (c : F) =
      transvectionPowerLift e hq hij ((c : F)⁻¹) * rootWeylPowerLift e hq i j hij (-c⁻¹) *
        transvectionPowerLift e hq hij ((c : F)⁻¹) := by
  have hneg := transvectionPowerLift_neg e hq he hc hk hij ((c : F)⁻¹)
  have h₁ : ((-c⁻¹ : Fˣ) : F) = -(c : F)⁻¹ := by simp
  have h₂ : -(((-c⁻¹)⁻¹ : Fˣ) : F) = c := by simp
  rw [rootWeylPowerLift, h₁, h₂, hneg]
  group

include he hc hk in
/-- Conjugation by the canonical coroot lift scales the root parameter by the square. -/
theorem rootCorootPowerLift_conj {i j : Fin m} (hij : i ≠ j) (y : Fˣ) (a : F) :
    rootCorootPowerLift e hq hij y * transvectionPowerLift e hq hij a *
        (rootCorootPowerLift e hq hij y)⁻¹ =
      transvectionPowerLift e hq hij ((y : F) * y * a) := by
  let d : Fin m → Fˣ := fun k => if k = i then y else if k = j then y⁻¹ else 1
  have hg : toGL (q (rootCorootPowerLift e hq hij y)) = monomialRepresentative 1 d := by
    rw [toGL_rootCorootPowerLift e hq he hc hk, monomialRepresentative, map_one, one_mul]
  have hd : ((d i / d j : Fˣ) : F) = (y : F) * y := by
    simp [d, hij.symm]
  have h := conj_transvectionPowerLift e hq hc hk (rootCorootPowerLift e hq hij y) hij hij
    ((d i / d j : Fˣ) : F) (monomial_conj_transvection _ 1 d hg hij) a
  rwa [hd] at h

include he hc hk in
/-- The rank-one Bruhat identity for the canonical root lifts: for `d = 1 + c b` with `c` and
`d` units, the product `u(-b/d) ū(c) u(b) ū(-c/d)` is the ratio of the coroot lifts at `-1/c`
and `-d/c`. Over the linear group it is the diagonal matrix with entries `d⁻¹` and `d`. -/
theorem transvectionPowerLift_bruhat {i j : Fin m} (hij : i ≠ j) (c d : Fˣ) (b : F)
    (hd : (d : F) = 1 + c * b) :
    transvectionPowerLift e hq hij (-(b * (d : F)⁻¹)) * transvectionPowerLift e hq hij.symm c *
        transvectionPowerLift e hq hij b *
        transvectionPowerLift e hq hij.symm ((-(c * d⁻¹) : Fˣ) : F) =
      rootCorootPowerLift e hq hij (-c⁻¹) * (rootCorootPowerLift e hq hij (-(d * c⁻¹)))⁻¹ := by
  have hc0 : (c : F) ≠ 0 := c.ne_zero
  have hd0 : (d : F) ≠ 0 := d.ne_zero
  rw [transvectionPowerLift_symm_eq e hq he hc hk hij c,
    transvectionPowerLift_symm_eq e hq he hc hk hij (-(c * d⁻¹))]
  have hinv : (-(c * d⁻¹))⁻¹ = -(d * c⁻¹) := by
    apply Units.ext
    simp only [Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mul]
    field_simp
  have hnn : -(-(d * c⁻¹)) = d * c⁻¹ := neg_neg _
  have hval : (((-(c * d⁻¹) : Fˣ) : F))⁻¹ = -((d : F) * (c : F)⁻¹) := by
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [hinv, hnn, hval]
  set u := transvectionPowerLift e hq hij with hu
  set w := rootWeylPowerLift e hq i j hij with hw
  set h := rootCorootPowerLift e hq hij with hh
  have hadd (a b : F) : u (a + b) = u a * u b := transvectionPowerLift_add e hq he hc hk hij a b
  have hzero : u 0 = 1 := transvectionPowerLift_zero e hq he hc hk hij
  -- collapse the root elements between the two Weyl lifts
  have hmid : u ((c : F)⁻¹) * u b * u (-((d : F) * (c : F)⁻¹)) = 1 := by
    rw [← hadd, ← hadd, ← hzero]
    congr 1
    rw [hd]
    field_simp
    ring
  have hleft : u (-(b * (d : F)⁻¹)) * u ((c : F)⁻¹) = u ((c : F)⁻¹ * (d : F)⁻¹) := by
    rw [← hadd]
    congr 1
    field_simp
    linear_combination hd
  -- the two Weyl lifts give the coroot ratio
  have hww : w (-c⁻¹) * w (d * c⁻¹) = h (-c⁻¹) * (h (-(d * c⁻¹)))⁻¹ := by
    have hneg : w (d * c⁻¹) = (w (-(d * c⁻¹)))⁻¹ := by
      rw [← rootWeylPowerLift_neg e hq he hc hk hij, neg_neg]
    rw [hneg]
    simp only [hh, rootCorootPowerLift]
    rw [← hw]
    group
  -- conjugating the last root element across the coroot ratio
  have hconj (y : Fˣ) (a : F) : (h y)⁻¹ * u a * h y = u (a / ((y : F) * y)) := by
    have h₀ := rootCorootPowerLift_conj e hq he hc hk hij y (a / ((y : F) * y))
    rw [← hh, ← hu] at h₀
    have hy : (y : F) * y ≠ 0 := mul_ne_zero y.ne_zero y.ne_zero
    rw [mul_div_cancel₀ _ hy] at h₀
    rw [← h₀]
    group
  have hX : h (-c⁻¹) * (h (-(d * c⁻¹)))⁻¹ * u (-((d : F) * (c : F)⁻¹)) =
      u (-((c : F)⁻¹ * (d : F)⁻¹)) * (h (-c⁻¹) * (h (-(d * c⁻¹)))⁻¹) := by
    have h₁ := hconj (-(d * c⁻¹)) (-((d : F) * (c : F)⁻¹))
    have h₂ := rootCorootPowerLift_conj e hq he hc hk hij (-c⁻¹)
      (-((d : F) * (c : F)⁻¹) / (((-(d * c⁻¹) : Fˣ) : F) * ((-(d * c⁻¹) : Fˣ) : F)))
    rw [← hh, ← hu] at h₂
    have harg : (((-c⁻¹ : Fˣ) : F)) * ((-c⁻¹ : Fˣ) : F) *
        (-((d : F) * (c : F)⁻¹) / (((-(d * c⁻¹) : Fˣ) : F) * ((-(d * c⁻¹) : Fˣ) : F))) =
        -((c : F)⁻¹ * (d : F)⁻¹) := by
      simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [harg] at h₂
    calc
      _ = h (-c⁻¹) * ((h (-(d * c⁻¹)))⁻¹ * u (-((d : F) * (c : F)⁻¹)) * h (-(d * c⁻¹))) *
          (h (-c⁻¹))⁻¹ * (h (-c⁻¹) * (h (-(d * c⁻¹)))⁻¹) := by group
      _ = _ := by rw [h₁, h₂]
  calc
    _ = u (-(b * (d : F)⁻¹)) * u ((c : F)⁻¹) * w (-c⁻¹) *
          (u ((c : F)⁻¹) * u b * u (-((d : F) * (c : F)⁻¹))) * w (d * c⁻¹) *
          u (-((d : F) * (c : F)⁻¹)) := by group
    _ = u ((c : F)⁻¹ * (d : F)⁻¹) * (w (-c⁻¹) * w (d * c⁻¹)) *
          u (-((d : F) * (c : F)⁻¹)) := by rw [hmid, hleft]; group
    _ = u ((c : F)⁻¹ * (d : F)⁻¹) * u (-((c : F)⁻¹ * (d : F)⁻¹)) *
          (h (-c⁻¹) * (h (-(d * c⁻¹)))⁻¹) := by rw [hww, mul_assoc, hX, ← mul_assoc]
    _ = _ := by
      rw [← hadd, add_neg_cancel, hzero, one_mul]

end SpecialLinear

section Cover

variable {F : Type*} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The part of the cover lying over determinant-one matrices. -/
def kpDetOnePreimage : Subgroup σ.Extension :=
  (GeneralLinear.determinant.comp (projection σ)).ker

theorem det_projection_of_mem_kpDetOnePreimage {x : σ.Extension} (hx : x ∈ kpDetOnePreimage σ) :
    (projection σ x).val.det = 1 := by
  have h := congrArg Units.val (MonoidHom.mem_ker.mp hx)
  simpa using h

/-- The projection of the determinant-one part of the cover to the special linear group. -/
def kpDetOneProjection : kpDetOnePreimage σ →* SpecialLinearGroup (Fin r) F where
  toFun x := ⟨(projection σ x.val).val, det_projection_of_mem_kpDetOnePreimage σ x.property⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
    rfl

@[simp]
theorem toGL_kpDetOneProjection (x : kpDetOnePreimage σ) :
    toGL (kpDetOneProjection σ x) = projection σ x.val :=
  Units.ext rfl

theorem kpDetOneProjection_surjective : Function.Surjective (kpDetOneProjection σ) := by
  intro g
  obtain ⟨y, hy⟩ := projection_surjective σ (toGL g)
  refine ⟨⟨y, ?_⟩, ?_⟩
  · apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change (projection σ y).val.det = 1
    rw [hy]
    exact g.property
  · apply Subtype.ext
    change (projection σ y).val = g.val
    rw [hy]
    rfl

theorem projection_eq_one_of_mem_ker {x : kpDetOnePreimage σ}
    (hx : x ∈ (kpDetOneProjection σ).ker) : projection σ x.val = 1 := by
  have h := congrArg toGL (MonoidHom.mem_ker.mp hx)
  rwa [toGL_kpDetOneProjection, map_one] at h

theorem kpDetOneProjection_ker_le_center :
    (kpDetOneProjection σ).ker ≤ Subgroup.center (kpDetOnePreimage σ) := by
  intro x hx
  have hc := σ.ker_projection_le_center (projection_eq_one_of_mem_ker σ hx)
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro y
  exact Subtype.ext (hc y.val)

theorem kpDetOneProjection_ker_pow :
    ∀ z ∈ (kpDetOneProjection σ).ker, z ^ n = 1 := by
  intro z hz
  apply Subtype.ext
  simpa using σ.ker_projection_pow n (fun a => Subtype.ext a.property) z.val
    (projection_eq_one_of_mem_ker σ hz)

/-- The canonical lift to the cover of the root element `1 + a E_{ij}`: the `n`-th power of a
lift of `1 + n⁻¹ a E_{ij}`. -/
def kpCanonicalRootLift {i j : Fin r} (hij : i ≠ j) (a : F) : σ.Extension :=
  (transvectionPowerLift n (kpDetOneProjection_surjective σ) hij a).val

/-- The canonical lift of the coroot element with entries `x` and `x⁻¹` in positions `i`
and `j`, built from the canonical root lifts. -/
def kpCorootLift {i j : Fin r} (hij : i ≠ j) (x : Fˣ) : σ.Extension :=
  (rootCorootPowerLift n (kpDetOneProjection_surjective σ) hij x).val

variable (hn : (n : F) ≠ 0)

include hn in
@[simp]
theorem projection_kpCanonicalRootLift {i j : Fin r} (hij : i ≠ j) (a : F) :
    projection σ (kpCanonicalRootLift σ hij a) = GeneralLinear.transvectionUnit i j hij a := by
  have h := congrArg toGL
    (transvectionPowerLift_projects n (kpDetOneProjection_surjective σ) hn hij a)
  rw [toGL_kpDetOneProjection] at h
  exact h.trans (Units.ext rfl)

include hn in
@[simp]
theorem projection_kpCorootLift {i j : Fin r} (hij : i ≠ j) (x : Fˣ) :
    projection σ (kpCorootLift σ hij x) = diagonalUnits (kpRootDiagonal i j x) := by
  have h := toGL_rootCorootPowerLift n (kpDetOneProjection_surjective σ) hn
    (kpDetOneProjection_ker_le_center σ) (kpDetOneProjection_ker_pow σ) hij x
  rw [toGL_kpDetOneProjection] at h
  rw [kpCorootLift, h]
  congr 1
  funext k
  rw [kpRootDiagonal_apply hij]

include hn in
theorem kpCanonicalRootLift_add {i j : Fin r} (hij : i ≠ j) (a b : F) :
    kpCanonicalRootLift σ hij (a + b) = kpCanonicalRootLift σ hij a * kpCanonicalRootLift σ hij b := by
  rw [kpCanonicalRootLift, transvectionPowerLift_add n _ hn (kpDetOneProjection_ker_le_center σ)
    (kpDetOneProjection_ker_pow σ)]
  rfl

include hn in
theorem kpCanonicalRootLift_zero {i j : Fin r} (hij : i ≠ j) : kpCanonicalRootLift σ hij 0 = 1 := by
  rw [kpCanonicalRootLift, transvectionPowerLift_zero n _ hn (kpDetOneProjection_ker_le_center σ)
    (kpDetOneProjection_ker_pow σ)]
  rfl

include hn in
theorem kpCanonicalRootLift_neg {i j : Fin r} (hij : i ≠ j) (a : F) :
    kpCanonicalRootLift σ hij (-a) = (kpCanonicalRootLift σ hij a)⁻¹ := by
  rw [kpCanonicalRootLift, transvectionPowerLift_neg n _ hn (kpDetOneProjection_ker_le_center σ)
    (kpDetOneProjection_ker_pow σ)]
  rfl

/-- The canonical root lift as a homomorphism from the additive group. -/
def kpCanonicalRootLiftHom {i j : Fin r} (hij : i ≠ j) : Multiplicative F →* σ.Extension where
  toFun a := kpCanonicalRootLift σ hij a.toAdd
  map_one' := kpCanonicalRootLift_zero σ hn hij
  map_mul' a b := kpCanonicalRootLift_add σ hn hij a.toAdd b.toAdd

/-- Every conjugation carrying one root group linearly to another carries the canonical lifts
to the canonical lifts. -/
theorem kpCanonicalRootLift_conj (x : σ.Extension) {i j k l : Fin r} (hij : i ≠ j) (hkl : k ≠ l) (d : F)
    (hx : ∀ a : F, projection σ x * GeneralLinear.transvectionUnit i j hij a * (projection σ x)⁻¹ =
      GeneralLinear.transvectionUnit k l hkl (d * a))
    (a : F) : x * kpCanonicalRootLift σ hij a * x⁻¹ = kpCanonicalRootLift σ hkl (d * a) := by
  let hq := kpDetOneProjection_surjective σ
  let y₀ := (hq (transvection hij ((n : F)⁻¹ * a))).choose
  have hy₀ : kpDetOneProjection σ y₀ = transvection hij ((n : F)⁻¹ * a) := (hq _).choose_spec
  have hmem : x * y₀.val * x⁻¹ ∈ kpDetOnePreimage σ := by
    apply MonoidHom.mem_ker.mpr
    have h := MonoidHom.mem_ker.mp y₀.property
    simp only [MonoidHom.comp_apply, map_mul, map_inv] at h ⊢
    rw [h, mul_one, mul_inv_cancel]
  let y₁ : kpDetOnePreimage σ := ⟨_, hmem⟩
  have hy₁ : kpDetOneProjection σ y₁ = transvection hkl ((n : F)⁻¹ * (d * a)) := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_kpDetOneProjection]
    have h₀ := congrArg toGL hy₀
    rw [toGL_kpDetOneProjection] at h₀
    change projection σ x * projection σ y₀.val * (projection σ x)⁻¹ = _
    rw [h₀, show toGL (transvection hij ((n : F)⁻¹ * a)) =
      GeneralLinear.transvectionUnit i j hij ((n : F)⁻¹ * a) from Units.ext rfl, hx,
      mul_left_comm]
    exact Units.ext rfl
  have hc := kpDetOneProjection_ker_le_center σ
  have hk := kpDetOneProjection_ker_pow σ
  rw [kpCanonicalRootLift, kpCanonicalRootLift, transvectionPowerLift_eq_pow n hq hc hk hij a y₀ hy₀,
    transvectionPowerLift_eq_pow n hq hc hk hkl (d * a) y₁ hy₁]
  simp only [Subgroup.coe_pow, y₁]
  rw [conj_pow]

include hn in
/-- Every homomorphic lift of a root group to the cover is the canonical one. -/
theorem kpCanonicalRootLift_eq_of_hom {i j : Fin r} (hij : i ≠ j) (s : Multiplicative F →* σ.Extension)
    (hs : ∀ a : F, projection σ (s (Multiplicative.ofAdd a)) = GeneralLinear.transvectionUnit i j hij a)
    (a : F) : kpCanonicalRootLift σ hij a = s (Multiplicative.ofAdd a) := by
  have hmem (b : Multiplicative F) : s b ∈ kpDetOnePreimage σ := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change (projection σ (s (Multiplicative.ofAdd b.toAdd))).val.det = 1
    rw [hs]
    exact Matrix.det_transvection_of_ne i j hij _
  let s' : Multiplicative F →* kpDetOnePreimage σ := s.codRestrict _ hmem
  have hs' (b : F) : kpDetOneProjection σ (s' (Multiplicative.ofAdd b)) = transvection hij b := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_kpDetOneProjection]
    exact (hs b).trans (Units.ext rfl)
  have h := transvectionPowerLift_eq_of_hom n (kpDetOneProjection_surjective σ)
    (kpDetOneProjection_ker_le_center σ) (kpDetOneProjection_ker_pow σ) hn hij s' hs' a
  exact congrArg Subtype.val h

include hn in
/-- The rank-one Bruhat identity in the cover: for `d = 1 + c b` with `c` and `d` units,
`u(-b/d) ū(c) u(b) ū(-c/d)` is the ratio of the canonical coroot lifts at `-1/c` and `-d/c`. -/
theorem kpCanonicalRootLift_bruhat {i j : Fin r} (hij : i ≠ j) (c d : Fˣ) (b : F)
    (hd : (d : F) = 1 + c * b) :
    kpCanonicalRootLift σ hij (-(b * (d : F)⁻¹)) * kpCanonicalRootLift σ hij.symm c * kpCanonicalRootLift σ hij b *
        kpCanonicalRootLift σ hij.symm ((-(c * d⁻¹) : Fˣ) : F) =
      kpCorootLift σ hij (-c⁻¹) * (kpCorootLift σ hij (-(d * c⁻¹)))⁻¹ := by
  have h := congrArg Subtype.val (transvectionPowerLift_bruhat n (kpDetOneProjection_surjective σ)
    hn (kpDetOneProjection_ker_le_center σ) (kpDetOneProjection_ker_pow σ) hij c d b hd)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h
  exact h

/-- The canonical coroot lift has the same multiplicative defect as the cocycle section on the
diagonal coroot. -/
def KPCorootSectionDefect {i j : Fin r} (hij : i ≠ j) : Prop :=
  ∀ x y : Fˣ, kpCorootLift σ hij x * kpCorootLift σ hij y =
    inl σ (σ (diagonalUnits (kpRootDiagonal i j x), diagonalUnits (kpRootDiagonal i j y))) *
      kpCorootLift σ hij (x * y)

include hn in
/-- When the defects agree, the canonical coroot lift of an `n`-th power is the cocycle section
of the `n`-th power of the diagonal coroot. -/
theorem kpCorootLift_pow_eq_sectionMap {i j : Fin r} {hij : i ≠ j}
    (hD : KPCorootSectionDefect σ hij) (y : Fˣ) :
    kpCorootLift σ hij (y ^ n) = sectionMap σ (diagonalUnits (kpRootDiagonal i j y ^ n)) := by
  let s (x : Fˣ) := sectionMap σ (diagonalUnits (kpRootDiagonal i j x))
  let κ (x : Fˣ) := kpCorootLift σ hij x * (s x)⁻¹
  have hker (x : Fˣ) : projection σ (κ x) = 1 := by
    simp only [κ, s]
    rw [map_mul, map_inv, projection_kpCorootLift σ hn, projection_sectionMap, mul_inv_cancel]
  have hκ (x : Fˣ) : κ x ∈ Subgroup.center σ.Extension :=
    σ.ker_projection_le_center (MonoidHom.mem_ker.mpr (hker x))
  have hmul (x z : Fˣ) : κ (x * z) = κ x * κ z := by
    set t := σ (diagonalUnits (kpRootDiagonal i j x), diagonalUnits (kpRootDiagonal i j z)) with ht
    have hs : s x * s z = inl σ t * s (x * z) := by
      simp only [s, ht, NormalizedTwoCocycle.Extension.sectionMap_mul, map_mul]
    have hc := Subgroup.mem_center_iff.mp (hκ z)
    have hi := Subgroup.mem_center_iff.mp (σ.inl_mem_center t)
    have hk : kpCorootLift σ hij x * kpCorootLift σ hij z = inl σ t * kpCorootLift σ hij (x * z) :=
      hD x z
    calc
      κ (x * z) = inl σ t * κ (x * z) * (inl σ t)⁻¹ := by rw [← hi, mul_inv_cancel_right]
      _ = (kpCorootLift σ hij x * kpCorootLift σ hij z) * (s x * s z)⁻¹ := by
        rw [hk, hs]
        simp only [κ]
        group
      _ = kpCorootLift σ hij x * (κ z * (s x)⁻¹) := by
        simp only [κ]
        group
      _ = kpCorootLift σ hij x * ((s x)⁻¹ * κ z) := by rw [hc (s x)⁻¹]
      _ = κ x * κ z := by
        simp only [κ]
        group
  have hpow (k : ℕ) : κ (y ^ k) = κ y ^ k := by
    induction k with
    | zero =>
      have hs1 : s 1 = 1 := by
        simp only [s, map_one]
        rfl
      simp only [pow_zero, κ, hs1, inv_one, mul_one, kpCorootLift, rootCorootPowerLift,
        mul_inv_cancel, OneMemClass.coe_one]
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have h1 : κ (y ^ n) = 1 := by
    rw [hpow]
    exact σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ (hker y)
  rw [← map_pow]
  exact (mul_inv_eq_one.mp h1)

end Cover

end Langlands.KazhdanPatterson

end
