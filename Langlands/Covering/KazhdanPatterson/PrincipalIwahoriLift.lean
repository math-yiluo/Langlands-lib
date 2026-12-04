import Langlands.Covering.KazhdanPatterson.LiftedIwahori
import Langlands.Group.GL.PrincipalBlockFactorizationProof
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Group.GL.SingletonBlocks

/-! # Principal congruence subgroups inside the image of the lifted Iwahori-type subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Conductor (principalLevelSubgroup mem_principalCongruenceSubgroup_iff)

section Splitting

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  (P : IwahoriLevel F) (hV : HasTrivialCorootDefectsOn e hq he hc hk P.V)
  (hD : ∀ (k : Fin r), ∀ u ∈ P.V, (u : F) - 1 ∈ P.𝔞 → ∀ b : Fˣ,
    rootCorootPowerDefect e hq he hc hk (Fin.castSucc_lt_succ (i := k)).ne u b = 1)

theorem liftedIwahori_projection_injective :
    Function.Injective (q.comp (liftedIwahori e hq he hc hk P hV hD).subtype) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  exact Subtype.ext (eq_one_of_mem_liftedIwahori e hq he hc hk P hV hD w.property hw)

/-- The image of the lifted Iwahori-type subgroup in the special linear group. -/
abbrev liftedIwahoriImage : Subgroup (SpecialLinearGroup (Fin (r + 1)) F) :=
  (q.comp (liftedIwahori e hq he hc hk P hV hD).subtype).range

/-- The splitting over the image: the inverse of the projection on the lifted subgroup. -/
def liftedIwahoriSection : liftedIwahoriImage e hq he hc hk P hV hD →* W :=
  (liftedIwahori e hq he hc hk P hV hD).subtype.comp
    (MonoidHom.ofInjective (liftedIwahori_projection_injective e hq he hc hk P hV hD)).symm.toMonoidHom

theorem liftedIwahoriSection_projects (u : liftedIwahoriImage e hq he hc hk P hV hD) :
    q (liftedIwahoriSection e hq he hc hk P hV hD u) = u.val :=
  congrArg Subtype.val
    ((MonoidHom.ofInjective (liftedIwahori_projection_injective e hq he hc hk P hV hD)).apply_symm_apply u)

end Splitting

section Level

variable (F : Type*) [Field F] [ValuativeRel F]

set_option quotPrecheck false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

/-- The elements of `F` coming from the `a`-th power of the maximal ideal of the
valuation ring. -/
def principalLevelIdeal (a : ℕ) : AddSubgroup F :=
  (IsLocalRing.maximalIdeal 𝒪 ^ a).toAddSubgroup.map ((𝒪).subtype : 𝒪 →+* F).toAddMonoidHom

variable {F}

theorem mem_principalLevelIdeal {a : ℕ} {x : F} :
    x ∈ principalLevelIdeal F a ↔ ∃ y : 𝒪, y ∈ IsLocalRing.maximalIdeal 𝒪 ^ a ∧ (y : F) = x := by
  rw [principalLevelIdeal, AddSubgroup.mem_map]
  rfl

theorem mem_integer_of_mem_principalLevelIdeal {a : ℕ} {x : F}
    (hx : x ∈ principalLevelIdeal F a) : x ∈ 𝒪 := by
  obtain ⟨y, -, rfl⟩ := mem_principalLevelIdeal.mp hx
  exact y.property

theorem mul_mem_principalLevelIdeal {a : ℕ} {b x : F} (hb : b ∈ 𝒪)
    (hx : x ∈ principalLevelIdeal F a) : b * x ∈ principalLevelIdeal F a := by
  obtain ⟨y, hy, rfl⟩ := mem_principalLevelIdeal.mp hx
  exact mem_principalLevelIdeal.mpr ⟨⟨b, hb⟩ * y, Ideal.mul_mem_left _ _ hy, rfl⟩

/-- At a positive level, `1 + x` is a unit of the valuation ring. -/
theorem exists_integralUnit_one_add {a : ℕ} (ha : 0 < a) {x : F}
    (hx : x ∈ principalLevelIdeal F a) :
    ∃ u : Fˣ, u ∈ (𝒪).toSubmonoid.units ∧ (u : F) = 1 + x := by
  obtain ⟨y, hy, rfl⟩ := mem_principalLevelIdeal.mp hx
  have hm : y ∈ IsLocalRing.maximalIdeal 𝒪 := Ideal.pow_le_self ha.ne' hy
  have hu : IsUnit (1 + y) := by
    have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-y)
      ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.maximalIdeal 𝒪).neg_mem hm))
    rwa [sub_neg_eq_add] at h
  have h1 : ((Units.map (𝒪).subtype.toMonoidHom hu.unit : Fˣ) : F) = 1 + (y : F) := by
    simp
  exact ⟨Units.map (𝒪).subtype.toMonoidHom hu.unit,
    ⟨(hu.unit : 𝒪).property, ((hu.unit⁻¹ : 𝒪ˣ) : 𝒪).property⟩, h1⟩

/-- Iwahori-type integral data at a positive principal level `a`: the valuation ring, the
image of `𝔭ᵃ` below the diagonal, and a subgroup `V` of integral units on the diagonal that
contains every integral unit congruent to `1` modulo `𝔭ᵃ`. -/
def principalIwahoriLevel {a : ℕ} (ha : 0 < a) (V : Subgroup Fˣ)
    (hVO : V ≤ (𝒪).toSubmonoid.units)
    (hV : ∀ u ∈ (𝒪).toSubmonoid.units, (u : F) - 1 ∈ principalLevelIdeal F a → u ∈ V) :
    IwahoriLevel F where
  O := 𝒪
  𝔞 := principalLevelIdeal F a
  V := V
  le_O _ hx := mem_integer_of_mem_principalLevelIdeal hx
  mul_mem _ hb _ hx := mul_mem_principalLevelIdeal hb hx
  integral _ hv := hVO hv
  one_add_mem x hx := by
    obtain ⟨u, hu, hux⟩ := exists_integralUnit_one_add ha hx
    exact ⟨u, hV u hu (by rw [hux, add_sub_cancel_left]; exact hx), hux⟩

end Level

section Principal

variable {r : ℕ} {F W : Type*} [Field F] [ValuativeRel F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  {a : ℕ} (ha : 0 < a) {V : Subgroup Fˣ}
  (hVO : V ≤ (ValuativeRel.valuation F).integer.toSubmonoid.units)
  (hV : ∀ u ∈ (ValuativeRel.valuation F).integer.toSubmonoid.units,
    (u : F) - 1 ∈ principalLevelIdeal F a → u ∈ V)
  (hT : HasTrivialCorootDefectsOn e hq he hc hk (principalIwahoriLevel ha V hVO hV).V)
  (hD : ∀ (k : Fin r), ∀ u ∈ (principalIwahoriLevel ha V hVO hV).V,
    (u : F) - 1 ∈ (principalIwahoriLevel ha V hVO hV).𝔞 → ∀ b : Fˣ,
    rootCorootPowerDefect e hq he hc hk (Fin.castSucc_lt_succ (i := k)).ne u b = 1)

omit [Group W] [ValuativeRel F] in
private theorem partialProd_mem {m : ℕ} (t : Fin m → Fˣ) (ht : ∀ i, t i ∈ V) (j : Fin (m + 1)) :
    Fin.partialProd t j ∈ V := by
  refine Fin.inductionOn j (by simp only [Fin.partialProd_zero]; exact V.one_mem) ?_
  intro i ih
  rw [Fin.partialProd_succ]
  exact V.mul_mem ih (ht i)

/-- Every special linear matrix in the principal congruence subgroup of level `a` is the
projection of an element of the lifted Iwahori-type subgroup: its Iwahori factorization has
lower part in `𝔭ᵃ`, diagonal part in `1 + 𝔭ᵃ` and integral upper part. -/
theorem mem_liftedIwahoriImage_of_principal (g : SpecialLinearGroup (Fin (r + 1)) F)
    (hg : toGL g ∈ principalLevelSubgroup F r a) :
    g ∈ liftedIwahoriImage e hq he hc hk (principalIwahoriLevel ha V hVO hV) hT hD := by
  let P := principalIwahoriLevel ha V hVO hV
  let B := BlockShape.singletons (r + 1)
  obtain ⟨⟨l, d, u⟩, hldu⟩ :=
    BlockShape.principalLevelSubgroup_iwahoriProduct_surjective F r B a ha ⟨toGL g, hg⟩
  have hprod : l.val * d.val * u.val = toGL g := congrArg Subtype.val hldu
  have hcong (x : Matrix.GeneralLinearGroup (Fin (r + 1)) F)
      (hx : x ∈ principalLevelSubgroup F r a) (i j : Fin (r + 1)) :
      x i j - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) i j ∈ principalLevelIdeal F a := by
    obtain ⟨y, hy, hyx⟩ := ((mem_principalCongruenceSubgroup_iff _ _ _ x).mp hx).1 i j
    exact mem_principalLevelIdeal.mpr ⟨y, hy, hyx⟩
  -- The lower factor.
  have hlU := (B.mem_oppositeUnipotentSubgroup_iff F l.val).mp l.property.2
  have hlT : ∀ i j : Fin (r + 1), i < j → l.val i j = 0 := by
    intro i j hij
    have h := (B.mem_oppositeParabolic_iff F l.val).mp hlU.1 i j 0 0 hij
    rwa [BlockShape.singletons_index, BlockShape.singletons_index] at h
  have hl1 : ∀ i, l.val i i = 1 := by
    intro i
    have h := hlU.2 i 0 0
    rwa [BlockShape.singletons_index, ite_eq_left rfl] at h
  -- The upper factor.
  have huU : u.val ∈ GeneralLinear.upperUnipotent (r + 1) F := by
    rw [← BlockShape.singletons_unipotentSubgroup]
    exact u.property.2
  have huT := ((GeneralLinear.mem_upperUnipotent_iff (r + 1) F u.val).mp huU).1
  have hu1 := ((GeneralLinear.mem_upperUnipotent_iff (r + 1) F u.val).mp huU).2
  -- The diagonal factor.
  have hdT : ∀ i j : Fin (r + 1), i ≠ j → d.val i j = 0 := by
    obtain ⟨m, hm⟩ := d.property.2
    intro i j hij
    rw [← hm]
    have h := B.leviEmbedding_apply_ne F m (i := i) (j := j) 0 0 hij
    rwa [BlockShape.singletons_index, BlockShape.singletons_index] at h
  have hdiag : ∀ i, ∃ v ∈ V, (v : F) = d.val i i := by
    intro i
    obtain ⟨v, hv, hv'⟩ := P.one_add_mem _ (hcong d.val d.property.1 i i)
    exact ⟨v, hv, by rw [hv', Matrix.one_apply_eq, add_sub_cancel]⟩
  choose t htV ht using hdiag
  have hdmat : (d.val : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      Matrix.diagonal fun i => (t i : F) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, ht]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hdT i j hij
  -- Determinants.
  have hdetl : (l.val : Matrix (Fin (r + 1)) (Fin (r + 1)) F).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ (fun i j hij => hlT i j hij)]
    simp only [hl1, Finset.prod_const_one]
  have hdetu : (u.val : Matrix (Fin (r + 1)) (Fin (r + 1)) F).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular huT]
    simp only [hu1, Finset.prod_const_one]
  have hdett : ∏ i, t i = 1 := by
    have h := congrArg (fun x : Matrix.GeneralLinearGroup (Fin (r + 1)) F =>
      (x : Matrix (Fin (r + 1)) (Fin (r + 1)) F).det) hprod
    simp only [Units.val_mul, Matrix.det_mul, hdetl, hdetu, hdmat, Matrix.det_diagonal,
      one_mul, mul_one] at h
    apply Units.ext
    rw [Units.coe_prod, h]
    exact g.property
  -- The three factors in the special linear group.
  let lS : SpecialLinearGroup (Fin (r + 1)) F := ⟨l.val.val, hdetl⟩
  let uS : SpecialLinearGroup (Fin (r + 1)) F := ⟨u.val.val, hdetu⟩
  have hlS : lS ∈ P.lower (r + 1) := by
    refine ⟨hlT, hl1, fun i j hji => ?_⟩
    have h := hcong l.val l.property.1 i j
    rwa [Matrix.one_apply_ne hji.ne', sub_zero] at h
  have huS : uS ∈ P.upper (r + 1) := by
    refine mem_upperUnitriangularIn_of_entries P.O
      ((mem_slUpperUnipotent_iff uS).mpr ⟨huT, hu1⟩) fun i j hij => ?_
    have h := hcong u.val u.property.1 i j
    rw [Matrix.one_apply_ne hij.ne, sub_zero] at h
    exact mem_integer_of_mem_principalLevelIdeal h
  -- The torus parameters.
  let t₀ : detOneDiagonal r Fˣ := ⟨t, (mem_detOneDiagonal t).mpr hdett⟩
  have hx (k : Fin r) : simpleCorootCoordinates r Fˣ t₀ k ∈ V :=
    partialProd_mem t htV _
  let τ : Fin r → P.V := fun k => ⟨simpleCorootCoordinates r Fˣ t₀ k, hx k⟩
  have hτ : (simpleCorootCoordinates r Fˣ).symm (unitParameters P.V r τ) = t₀ :=
    (simpleCorootCoordinates r Fˣ).symm_apply_apply t₀
  have hTd : toGL (q (integralTorusLift e hq he hc hk hT τ)) = d.val := by
    rw [toGL_integralTorusLift_eq e hq he hc hk P hT τ]
    apply Units.ext
    rw [GeneralLinear.Iwasawa.diagonalUnits_val, hdmat]
    change Matrix.diagonal (fun i => ((((simpleCorootCoordinates r Fˣ).symm
      (unitParameters P.V r τ)).val i : Fˣ) : F)) = _
    rw [hτ]
  refine ⟨⟨iwahoriLowerLift e hq he hc hk P ⟨lS, hlS⟩ * integralTorusLift e hq he hc hk hT τ *
    iwahoriUpperLift e hq he hc hk P ⟨uS, huS⟩, ⟨lS, hlS⟩, τ, ⟨uS, huS⟩, rfl⟩, ?_⟩
  apply Matrix.SpecialLinearGroup.toGL_injective
  change toGL (q (iwahoriLowerLift e hq he hc hk P ⟨lS, hlS⟩ *
    integralTorusLift e hq he hc hk hT τ * iwahoriUpperLift e hq he hc hk P ⟨uS, huS⟩)) = _
  rw [map_mul, map_mul, map_mul, map_mul, iwahoriLowerLift_projects, iwahoriUpperLift_projects,
    hTd, ← hprod]
  have hl : toGL lS = l.val := Units.ext rfl
  have hu : toGL uS = u.val := Units.ext rfl
  exact congrArg₂ (· * ·) (congrArg (· * d.val) hl) hu

end Principal

end Langlands.KazhdanPatterson
