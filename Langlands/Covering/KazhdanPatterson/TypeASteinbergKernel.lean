import Langlands.Covering.KazhdanPatterson.TypeASteinbergFamily
import Langlands.Covering.BrylinskiDeligne.TypeAHigherRankSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelProof
import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel
import Langlands.KTheory.MilnorK2

/-!
# The kernel of the type A Steinberg projection in rank at least two

Let `St` be the type A Steinberg group of `typeASteinbergData (r + 2)` and
`π : St → SL_{r+3}(F)` its projection, sending the generators to the transvections. It is the
quotient of `St` by the normal closure of the torus defects (the multiplicativity relations (C)
of the torus words) that presents `SL_{r+3}(F)` (`typeAHigherRankSteinbergPresentation`). This
file proves the parts of Matsumoto's theorem that come from the relations alone:

* the torus defects are central, so the kernel of `π`, which is the normal closure of the torus
  defects by the presentation theorem, is central;
* the torus defects at all roots agree, they are bimultiplicative and they satisfy the
  Steinberg relation, so `{a, b} ↦ h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` defines a homomorphism
  `kernelMap` from `MilnorK2 F` onto the kernel of `π`.

The relation `c(a, 1 - a) = 1` is transported from the rank-one theorem through the
homomorphism from the rank-one Steinberg group given by the first two positions. The
remaining input to Matsumoto's theorem is the injectivity of `kernelMap`;
`hasMatsumotoKernel_of_injective` and `kernelMap_injective_of` reduce it to a homomorphism from
`St` to a group containing a copy of `MilnorK2 F` in which the defect
`h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` maps to the copy of `{a, b}`.

The arguments are those of Milnor, *Introduction to Algebraic K-Theory*, §9, Lemma 9.2 and
Corollaries 9.3–9.4, and §11, the canonical surjection from `K₂F` onto the kernel stated after
Theorem 11.1 (printed p. 93; the theorem itself is proved in §12), and of Steinberg, *Lectures on
Chevalley Groups*, §6 and §7.
-/

noncomputable section

namespace Langlands.KazhdanPatterson.TypeAKernel

open Covering.BrylinskiDeligne KTheory TypeAFamily
open scoped commutatorElement


variable (F : Type*) [Field F] (r : ℕ)

/-- The root generators of the type A Steinberg group. -/
abbrev gen : TypeARoot (r + 1) → F → TypeASteinbergGroup r F :=
  SteinbergGroup.rootGenerator (typeASteinbergData r)

theorem gen_rel : (typeASteinbergData r).SatisfiesSteinbergRelations (gen F r) :=
  SteinbergGroup.rootGenerator_satisfiesSteinbergRelations _

variable {F r}

/-- Torus defects in the Steinberg group are central (`r ≠ 1`). -/
theorem defect_mem_center (hr : r ≠ 1) {i j : Fin (r + 1)} (hij : i ≠ j) (a b : Fˣ) :
    defect (gen F r) i j a b ∈ Subgroup.center (TypeASteinbergGroup r F) := by
  have h : (MulAut.conj (defect (gen F r) i j a b)).toMonoidHom = MonoidHom.id _ := by
    apply SteinbergGroup.hom_ext
    rintro ⟨⟨k, l⟩, hkl⟩ t
    have := conj_defect_x (gen_rel F r) hr hij a b k l t
    rw [x_of_ne hkl] at this
    exact this
  rw [Subgroup.mem_center_iff]
  intro g
  have hg := DFunLike.congr_fun h g
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply] at hg
  nth_rewrite 1 [← hg]
  group

/-- The kernel of the projection is the normal closure of the torus defects. -/
theorem ker_eq (hr : 2 ≤ r) :
    (typeASteinbergProjection r F).ker =
      Subgroup.normalClosure (⋃ (α : TypeARoot (r + 1)) (a : Fˣ) (b : Fˣ),
        {SteinbergGroup.torusDefect (typeASteinbergData r) α a b}) := by
  rw [typeASteinbergProjection_eq_comp,
    MonoidHom.ker_comp_of_injective _ _ (typeAHigherRankSteinbergPresentation F r hr).1,
    SteinbergGroup.ker_toTorusDefectQuotient]

/-- The kernel of the projection is central. -/
theorem ker_le_center (hr : 2 ≤ r) :
    (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F) := by
  rw [ker_eq hr]
  apply Subgroup.normalClosure_le_normal
  intro z hz
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨i, j⟩, hij⟩, a, b, rfl⟩ := hz
  rw [SteinbergGroup.torusDefect, ← defect_of_ne hij]
  exact defect_mem_center (by omega) hij a b

/-- The defect does not change when the first position is moved, through conjugation by the
Weyl element `w_{ij}(1)`. -/
theorem defect_first (hr : r ≠ 1) {i j k : Fin (r + 1)} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (a b : Fˣ) : defect (gen F r) j k a b = defect (gen F r) i k a b := by
  have h₁ (t : F) : MulAut.conj (weyl (gen F r) i j 1) (x (gen F r) j k t) = x (gen F r) i k t := by
    rw [conj_weyl_right (gen_rel F r) hr hij hki hkj, Units.val_one, one_mul]
  have h₂ (t : F) : MulAut.conj (weyl (gen F r) i j 1) (x (gen F r) k j t) = x (gen F r) k i t := by
    rw [conj_weyl_right' (gen_rel F r) hr hij hki hkj, Units.val_one, inv_one, one_mul]
  rw [← conj_defect_of h₁ h₂, conj_eq_of_mem_center (defect_mem_center hr (Ne.symm hkj) a b)]

/-- The defect does not change when the second position is moved. -/
theorem defect_second (hr : r ≠ 1) {i j k : Fin (r + 1)} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (a b : Fˣ) : defect (gen F r) k j a b = defect (gen F r) k i a b := by
  have h₁ (t : F) : MulAut.conj (weyl (gen F r) i j 1) (x (gen F r) k j t) = x (gen F r) k i t := by
    rw [conj_weyl_right' (gen_rel F r) hr hij hki hkj, Units.val_one, inv_one, one_mul]
  have h₂ (t : F) : MulAut.conj (weyl (gen F r) i j 1) (x (gen F r) j k t) = x (gen F r) i k t := by
    rw [conj_weyl_right (gen_rel F r) hr hij hki hkj, Units.val_one, one_mul]
  rw [← conj_defect_of h₁ h₂, conj_eq_of_mem_center (defect_mem_center hr hkj a b)]

/-! ### Rank at least two: `SL_{r+3}` -/

variable (F r)

/-- The first position. -/
def p₀ : Fin (r + 3) := ⟨0, by omega⟩
/-- The second position. -/
def p₁ : Fin (r + 3) := ⟨1, by omega⟩
/-- The third position. -/
def p₂ : Fin (r + 3) := ⟨2, by omega⟩

theorem p₀_ne_p₁ : p₀ r ≠ p₁ r := by simp [p₀, p₁]
theorem p₀_ne_p₂ : p₀ r ≠ p₂ r := by simp [p₀, p₂]
theorem p₁_ne_p₂ : p₁ r ≠ p₂ r := by simp [p₁, p₂]

/-- The torus defect `h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` at the first simple root. -/
def d (a b : Fˣ) : TypeASteinbergGroup (r + 2) F :=
  defect (gen F (r + 2)) (p₀ r) (p₁ r) a b

variable {F r}

theorem hr₂ : r + 2 ≠ 1 := by omega

theorem d_mem_center (a b : Fˣ) : d F r a b ∈ Subgroup.center (TypeASteinbergGroup (r + 2) F) :=
  defect_mem_center hr₂ (p₀_ne_p₁ r) a b

theorem defect_first' (hr : r ≠ 1) {i j k : Fin (r + 1)} (hki : k ≠ i) (hkj : k ≠ j) (a b : Fˣ) :
    defect (gen F r) j k a b = defect (gen F r) i k a b := by
  by_cases hij : i = j
  · rw [hij]
  · exact defect_first hr hij hki hkj a b

theorem defect_second' (hr : r ≠ 1) {i j k : Fin (r + 1)} (hki : k ≠ i) (hkj : k ≠ j) (a b : Fˣ) :
    defect (gen F r) k j a b = defect (gen F r) k i a b := by
  by_cases hij : i = j
  · rw [hij]
  · exact defect_second hr hij hki hkj a b

/-- The torus defects at all roots agree with the defect at the first simple root. -/
theorem defect_eq_d {i j : Fin (r + 3)} (hij : i ≠ j) (a b : Fˣ) :
    defect (gen F (r + 2)) i j a b = d F r a b := by
  have h01 := p₀_ne_p₁ r
  have h02 := p₀_ne_p₂ r
  have h12 := p₁_ne_p₂ r
  unfold d
  by_cases hj0 : j = p₀ r
  · subst hj0
    by_cases hi1 : i = p₁ r
    · subst hi1
      rw [defect_second' hr₂ h12 h01.symm, defect_first' hr₂ h02.symm h12.symm,
        defect_second' hr₂ h01 h02]
    · rw [defect_second' hr₂ hi1 hij, defect_first' hr₂ h01.symm (Ne.symm hi1)]
  · rw [defect_first' hr₂ hj0 (Ne.symm hij), defect_second' hr₂ h01 (Ne.symm hj0)]

/-! ### Bimultiplicativity -/

theorem tor_mul_eq (v w : Fˣ) :
    tor (gen F (r + 2)) (p₀ r) (p₁ r) (v * w) =
      (d F r v w)⁻¹ * (tor (gen F (r + 2)) (p₀ r) (p₁ r) v * tor (gen F (r + 2)) (p₀ r) (p₁ r) w) := by
  rw [d, defect]; group

theorem tor₀₂_mul_eq (v w : Fˣ) :
    tor (gen F (r + 2)) (p₀ r) (p₂ r) (v * w) =
      (defect (gen F (r + 2)) (p₀ r) (p₂ r) v w)⁻¹ *
        (tor (gen F (r + 2)) (p₀ r) (p₂ r) v * tor (gen F (r + 2)) (p₀ r) (p₂ r) w) := by
  rw [defect]; group

/-- Milnor's commutator formula at positions `1, 2, 3`. -/
theorem commutator_tor₀₂_tor₀₁ (u v : Fˣ) :
    ⁅tor (gen F (r + 2)) (p₀ r) (p₂ r) u, tor (gen F (r + 2)) (p₀ r) (p₁ r) v⁆ = (d F r v u)⁻¹ :=
  commutator_tor_tor (gen_rel F (r + 2)) hr₂ (p₀_ne_p₂ r) (p₁_ne_p₂ r).symm (p₀_ne_p₁ r) u v

theorem d_mul_left (v w u : Fˣ) : d F r (v * w) u = d F r v u * d F r w u := by
  have h := commutator_tor₀₂_tor₀₁ (F := F) (r := r) u (v * w)
  rw [tor_mul_eq, commutator_mem_center_mul_right (inv_mem (d_mem_center v w)),
    commutator_mul_right_of_mem_center (by rw [commutator_tor₀₂_tor₀₁]; exact inv_mem (d_mem_center w u)),
    commutator_tor₀₂_tor₀₁, commutator_tor₀₂_tor₀₁, ← mul_inv_rev, inv_inj] at h
  rw [← h]
  exact (Subgroup.mem_center_iff.mp (d_mem_center w u) _).symm

theorem d_mul_right (v u w : Fˣ) : d F r v (u * w) = d F r v u * d F r v w := by
  have h := commutator_tor₀₂_tor₀₁ (F := F) (r := r) (u * w) v
  rw [tor₀₂_mul_eq, commutator_mem_center_mul_left
      (inv_mem (defect_mem_center hr₂ (p₀_ne_p₂ r) u w)),
    commutator_mul_left_of_mem_center (by rw [commutator_tor₀₂_tor₀₁]; exact inv_mem (d_mem_center v w)),
    commutator_tor₀₂_tor₀₁, commutator_tor₀₂_tor₀₁, ← mul_inv_rev, inv_inj] at h
  exact h.symm

theorem d_one_right (a : Fˣ) : d F r a 1 = 1 := by
  rw [d, defect, tor_one (gen_rel F (r + 2)), mul_one, mul_one, mul_inv_cancel]

/-! ### The Steinberg relation, from the rank-one theorem -/

variable (r) in
/-- The first two positions. -/
def emb (i : Fin 2) : Fin (r + 3) := ⟨i.val, by omega⟩

variable (F r) in
/-- The family on the roots of `SL₂` given by the first two positions. -/
def rankOneFamily (α : TypeARoot 2) (t : F) : TypeASteinbergGroup (r + 2) F :=
  x (gen F (r + 2)) (emb r α.val.1) (emb r α.val.2) t

theorem rankOneFamily_rel :
    (typeASteinbergData 1).SatisfiesSteinbergRelations (rankOneFamily F r) := by
  refine ⟨fun α s t => x_add (gen_rel F (r + 2)) _ _ s t, ?_⟩
  have hrank : (typeASteinbergData 1).rank = .one := rfl
  rw [hrank]
  rintro ⟨⟨i, j⟩, hij⟩ a u
  have hne : emb r i ≠ emb r j := fun h => hij (Fin.ext (by have h' := congrArg Fin.val h; exact h'))
  exact weyl_rankOne (gen_rel F (r + 2)) hr₂ hne a u

variable (F r) in
/-- The homomorphism from the rank-one Steinberg group given by the first two positions. -/
def rankOneHom : TypeASteinbergGroup 1 F →* TypeASteinbergGroup (r + 2) F :=
  SteinbergGroup.evaluate (typeASteinbergData 1) (rankOneFamily F r) rankOneFamily_rel

theorem rankOneHom_torusDefect (a b : Fˣ) :
    rankOneHom F r (SteinbergGroup.torusDefect (typeASteinbergData 1) (TypeARoot.simple 0) a b) =
      d F r a b := by
  simp only [SteinbergGroup.torusDefect, SteinbergPresentationData.map_torusDefectWord,
    rankOneHom, SteinbergGroup.evaluate_rootGenerator]
  rfl

theorem d_one_sub_mul (a b : Fˣ) (ha : a ≠ 1) :
    d F r a b = d F r a (oneSubUnit a ha * b) := by
  obtain ⟨_, e, he⟩ := typeARankOneMatsumotoKernel F
  have h₀ : TypeARoot.simple (m := 1) 0 ∈ Set.range (TypeARoot.simple (m := 1)) := ⟨0, rfl⟩
  rw [← rankOneHom_torusDefect, ← rankOneHom_torusDefect, ← he _ h₀, ← he _ h₀]
  congr 3
  exact (SymplecticSteinbergK2.universalCocycle F).one_sub_mul a b ha

theorem d_steinberg (a b : Fˣ) (hab : (a : F) + (b : F) = 1) : d F r a b = 1 := by
  have ha : a ≠ 1 := by
    rintro rfl
    rw [Units.val_one, add_eq_left] at hab
    exact b.ne_zero hab
  have hb : b = oneSubUnit a ha * 1 := by
    ext
    rw [mul_one, coe_oneSubUnit, ← hab, add_sub_cancel_left]
  rw [hb, ← d_one_sub_mul, d_one_right]

/-! ### The homomorphism from Milnor's `K₂` onto the kernel -/

/-- The kernel of the projection is commutative, being central. -/
instance kerCommGroup : CommGroup (typeASteinbergProjection (r + 2) F).ker :=
  { (inferInstance : Group (typeASteinbergProjection (r + 2) F).ker) with
    mul_comm := fun a b => Subtype.ext
      ((Subgroup.mem_center_iff.mp (ker_le_center (by omega) a.2) b.val).symm) }

theorem d_mem_ker (a b : Fˣ) : d F r a b ∈ (typeASteinbergProjection (r + 2) F).ker := by
  have h := typeASteinbergProjection_torusDefect (r := r + 2) (F := F)
    ⟨(p₀ r, p₁ r), p₀_ne_p₁ r⟩ a b
  rw [SteinbergGroup.torusDefect, ← defect_of_ne (p₀_ne_p₁ r)] at h
  exact h

variable (F r) in
/-- The torus defect at the first simple root, as a Steinberg symbol with values in the
kernel. -/
def kernelSymbol : SteinbergSymbol F (typeASteinbergProjection (r + 2) F).ker where
  toFun a b := ⟨d F r a b, d_mem_ker a b⟩
  map_mul_left' a₁ a₂ b := Subtype.ext (d_mul_left a₁ a₂ b)
  map_mul_right' a b₁ b₂ := Subtype.ext (d_mul_right a b₁ b₂)
  steinberg' a b hab := Subtype.ext (d_steinberg a b hab)

variable (F r) in
/-- The homomorphism `{a, b} ↦ h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` from Milnor's `K₂` to the
kernel of the projection. -/
def kernelMap : MilnorK2 F →* (typeASteinbergProjection (r + 2) F).ker :=
  MilnorK2.lift (kernelSymbol F r)

theorem kernelMap_symbol (a b : Fˣ) :
    (kernelMap F r (MilnorK2.symbol F a b) : TypeASteinbergGroup (r + 2) F) = d F r a b :=
  rfl

theorem kernelMap_surjective : Function.Surjective (kernelMap F r) := by
  let R := ((typeASteinbergProjection (r + 2) F).ker.subtype.comp (kernelMap F r)).range
  have hR : R ≤ Subgroup.center _ := by
    rintro _ ⟨z, rfl⟩
    exact ker_le_center (by omega) (kernelMap F r z).2
  have := Subgroup.normal_of_le_center hR
  have hK : (typeASteinbergProjection (r + 2) F).ker ≤ R := by
    rw [ker_eq (by omega)]
    apply Subgroup.normalClosure_le_normal
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨⟨⟨i, j⟩, hij⟩, a, b, rfl⟩ := hz
    rw [SteinbergGroup.torusDefect, ← defect_of_ne hij, defect_eq_d hij]
    exact ⟨MilnorK2.symbol F a b, kernelMap_symbol a b⟩
  intro k
  obtain ⟨z, hz⟩ := hK k.2
  exact ⟨z, Subtype.ext hz⟩

/-- `kernelMap` is injective as soon as some homomorphism from the Steinberg group sends each
defect `h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` to the image of `{a, b}` under an injective
homomorphism from `MilnorK2 F`. -/
theorem kernelMap_injective_of {E : Type*} [Group E] (Φ : TypeASteinbergGroup (r + 2) F →* E)
    (ι : MilnorK2 F →* E) (hι : Function.Injective ι)
    (h : ∀ a b : Fˣ, Φ (d F r a b) = ι (MilnorK2.symbol F a b)) :
    Function.Injective (kernelMap F r) := by
  have heq : Φ.comp ((typeASteinbergProjection (r + 2) F).ker.subtype.comp (kernelMap F r)) =
      ι := by
    apply MonoidHom.ext
    intro z
    obtain ⟨t, rfl⟩ := MilnorK2.ofTensor_surjective z
    let w := Multiplicative.toAdd t
    change Φ.comp ((typeASteinbergProjection (r + 2) F).ker.subtype.comp (kernelMap F r))
        (MilnorK2.ofTensor F (Multiplicative.ofAdd w)) = ι (MilnorK2.ofTensor F (Multiplicative.ofAdd w))
    induction w using TensorProduct.inductionOn with
    | tmul a b => exact h a.toMul b.toMul
    | add a b ha hb => simp only [ofAdd_add, map_mul, ha, hb]
  intro z₁ z₂ hz
  apply hι
  rw [← heq]
  exact congrArg (fun k : (typeASteinbergProjection (r + 2) F).ker => Φ k.val) hz

/-- Matsumoto's theorem for `SL_{r+3}` follows from the injectivity of `kernelMap`. -/
theorem hasMatsumotoKernel_of_injective (hinj : Function.Injective (kernelMap F r)) :
    SteinbergGroup.HasMatsumotoKernel (typeASteinbergProjection (r + 2) F)
      (Set.range (TypeARoot.simple (m := r + 2))) (MilnorK2.symbol F) := by
  refine ⟨ker_le_center (by omega), MulEquiv.ofBijective (kernelMap F r)
    (⟨hinj, kernelMap_surjective⟩ : Function.Bijective _), ?_⟩
  rintro _ ⟨i, rfl⟩ a b
  show (kernelMap F r (MilnorK2.symbol F a b) : TypeASteinbergGroup (r + 2) F) = _
  rw [kernelMap_symbol, SteinbergGroup.torusDefect,
    ← defect_of_ne (TypeARoot.simple i).property, defect_eq_d (TypeARoot.simple i).property]

end Langlands.KazhdanPatterson.TypeAKernel
