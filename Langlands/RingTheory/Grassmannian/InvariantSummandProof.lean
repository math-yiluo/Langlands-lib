import Langlands.RingTheory.Grassmannian.InvariantSummand
import Langlands.RingTheory.Grassmannian.FlagLocus
import Langlands.GroupScheme.Cartier.FiniteDualLinearBaseChange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Matrix.Block
import Langlands.AnthropicFLT.Theorems.Thm_Module_Grassmannian_exists_scheme_represents_and_isClosedImmersion_toProjSpace
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_isClosedImmersion_represents_of_forall_exists_ideal

/-! # A projective scheme of invariant summands via the annihilator -/

noncomputable section

open Matrix CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct

universe u

namespace Langlands.Grassmannian.InvariantSummand

set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] [DecidableEq I]

section Double

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Send a pair to the class of its first member and the restriction of its second
member, viewed as a functional, to `U`. -/
def pairQuot (U : Submodule A (I → A)) :
    (I ⊕ I → A) →ₗ[A] ((I → A) ⧸ U) × Module.Dual A U :=
  (U.mkQ.prodMap (U.subtype.dualMap.comp (dotProductEquiv A I).toLinearMap)).comp
    (LinearEquiv.sumArrowLequivProdArrow I I A A).toLinearMap

def paired (U : Submodule A (I → A)) : Submodule A (I ⊕ I → A) :=
  LinearMap.ker (pairQuot U)

lemma mem_paired {U : Submodule A (I → A)} {z : I ⊕ I → A} :
    z ∈ paired U ↔ z ∘ Sum.inl ∈ U ∧ ∀ x ∈ U, (z ∘ Sum.inr) ⬝ᵥ x = 0 := by
  rw [paired, LinearMap.mem_ker, Prod.ext_iff]
  change U.mkQ (z ∘ Sum.inl) = 0 ∧ _ ↔ _
  rw [← LinearMap.mem_ker, U.ker_mkQ]
  exact and_congr_right fun _ => ⟨fun h x hx => DFunLike.congr_fun h ⟨x, hx⟩,
    fun h => LinearMap.ext fun x => h x.val x.property⟩

lemma left_mem_paired {U : Submodule A (I → A)} {x : I → A} :
    Sum.elim x 0 ∈ paired U ↔ x ∈ U := by
  rw [mem_paired]
  change x ∈ U ∧ (∀ y ∈ U, (0 : I → A) ⬝ᵥ y = 0) ↔ _
  simp

lemma paired_injective : Function.Injective (paired (I := I) (A := A)) := by
  intro U V h
  ext x
  rw [← left_mem_paired, h, left_mem_paired]

lemma split_of_projective (U : Submodule A (I → A)) (h : Module.Projective A ((I → A) ⧸ U)) :
    ∃ r : (I → A) →ₗ[A] U, ∀ x : U, r x.val = x := by
  obtain ⟨E, hE, rfl⟩ := exists_projection U h
  exact ⟨E.mulVecLin.rangeRestrict, fun x => Subtype.ext ((mem_cols hE).mp x.property)⟩

lemma surjective_pairQuot (U : Submodule A (I → A))
    (h : Module.Projective A ((I → A) ⧸ U)) : Function.Surjective (pairQuot U) := by
  obtain ⟨r, hr⟩ := split_of_projective U h
  rintro ⟨y, g⟩
  obtain ⟨x, rfl⟩ := U.mkQ_surjective y
  obtain ⟨v, hv⟩ := (dotProductEquiv A I).surjective (g.comp r)
  refine ⟨Sum.elim x v, Prod.ext rfl ?_⟩
  change U.subtype.dualMap (dotProductEquiv A I v) = g
  rw [hv]
  exact LinearMap.ext fun z => congrArg g (hr z)

omit [Fintype I] [DecidableEq I] in
lemma split_equiv (U : Submodule A (I → A)) (r : (I → A) →ₗ[A] U)
    (hr : ∀ x : U, r x.val = x) : Nonempty ((I → A) ≃ₗ[A] ((I → A) ⧸ U) × U) := by
  refine ⟨LinearEquiv.ofBijective (U.mkQ.prod r) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Prod.ext_iff.mp (LinearMap.mem_ker.mp hx)
    have hxU : x ∈ U := by rw [← U.ker_mkQ]; exact LinearMap.mem_ker.mpr hx₁
    exact congrArg Subtype.val ((hr ⟨x, hxU⟩).symm.trans hx₂)
  · rintro ⟨y, u⟩
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    refine ⟨x + (u - r x).val, Prod.ext ?_ ?_⟩
    · change U.mkQ (x + (u - r x).val) = U.mkQ x
      have hz : U.mkQ (u - r x).val = 0 := LinearMap.mem_ker.mp (by
        rw [U.ker_mkQ]; exact (u - r x).property)
      rw [map_add, hz, add_zero]
    · change r (x + (u - r x).val) = u
      rw [map_add, hr, add_sub_cancel]

lemma paired_rank (U : Submodule A (I → A)) (h : Module.Projective A ((I → A) ⧸ U))
    (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) ((I ⊕ I → A) ⧸ paired U) p = Fintype.card I := by
  obtain ⟨r, hr⟩ := split_of_projective U h
  have : Module.Projective A U := Module.Projective.of_split U.subtype r (LinearMap.ext hr)
  have : Module.Finite A U := Module.Finite.of_surjective r (fun x => ⟨_, hr x⟩)
  obtain ⟨e⟩ := split_equiv U r hr
  let d := Langlands.GroupScheme.Cartier.FiniteDual.moduleDualBaseChange A p.asIdeal.ResidueField U
  have hd : Module.rankAtStalk (R := A) (Module.Dual A U) p = Module.rankAtStalk (R := A) U p := by
    rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq, d.finrank_eq, Subspace.dual_finrank_eq]
  let q := (pairQuot U).quotKerEquivOfSurjective (surjective_pairQuot U h)
  rw [paired, Module.rankAtStalk_eq_of_equiv q, Module.rankAtStalk_prod, Pi.add_apply, hd,
    ← Pi.add_apply, ← Module.rankAtStalk_prod, ← Module.rankAtStalk_eq_of_equiv e]
  have : Nontrivial A := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_fintype_fun_eq_card]
  rfl

/-- The doubled projector has second image the annihilator of the first. -/
def doubled (E : Matrix I I A) : Matrix (I ⊕ I) (I ⊕ I) A :=
  fromBlocks E 0 0 (1 - Eᵀ)

lemma doubled_sq {E : Matrix I I A} (h : E * E = E) : doubled E * doubled E = doubled E := by
  have ht : Eᵀ * Eᵀ = Eᵀ := by rw [← Matrix.transpose_mul, h]
  simp [doubled, fromBlocks_multiply, h, mul_sub, sub_mul, ht]

omit [Fintype I] in
lemma map_doubled (f : A →+* B) (E : Matrix I I A) :
    (doubled E).map f = doubled (E.map f) := by
  ext (i | i) (j | j) <;> simp [doubled, Matrix.one_apply, apply_ite f]

lemma annihilates_cols (E : Matrix I I A) (v : I → A) :
    (∀ x ∈ cols E, v ⬝ᵥ x = 0) ↔ Eᵀ *ᵥ v = 0 := by
  rw [mulVec_transpose]
  constructor
  · intro h
    funext i
    rw [← dotProduct_single_one (v ᵥ* E) i, ← dotProduct_mulVec]
    exact h _ ⟨_, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    rw [mulVecLin_apply, dotProduct_mulVec, h, zero_dotProduct]

lemma cols_doubled {E : Matrix I I A} (h : E * E = E) : cols (doubled E) = paired (cols E) := by
  ext z
  rw [mem_cols (doubled_sq h), mem_paired, mem_cols h, annihilates_cols, doubled,
    fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, sub_mulVec, one_mulVec]
  constructor
  · intro he
    have h₁ := congrArg (fun w => w ∘ Sum.inl) he
    have h₂ := congrArg (fun w => w ∘ Sum.inr) he
    exact ⟨h₁, sub_eq_self.mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, sub_zero]
    funext i
    cases i <;> rfl

lemma extend_paired (f : A →+* B) (U : Submodule A (I → A))
    (h : Module.Projective A ((I → A) ⧸ U)) : extend f (paired U) = paired (extend f U) := by
  obtain ⟨E, hE, rfl⟩ := exists_projection U h
  rw [← cols_doubled hE, extend_cols, extend_cols, map_doubled, cols_doubled]
  rw [← Matrix.map_mul, hE]

lemma paired_projective (U : Submodule A (I → A)) (h : Module.Projective A ((I → A) ⧸ U)) :
    Module.Projective A ((I ⊕ I → A) ⧸ paired U) := by
  obtain ⟨E, hE, rfl⟩ := exists_projection U h
  rw [← cols_doubled hE]
  exact projective_cols (doubled_sq hE)

omit [DecidableEq I] in
lemma block_apply (F : Matrix (I ⊕ I) (I ⊕ I) A) (x : I → A) :
    (F *ᵥ Sum.elim x 0) ∘ Sum.inl = F.toBlocks₁₁ *ᵥ x := by
  funext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₁₁]

lemma block_projection {F : Matrix (I ⊕ I) (I ⊕ I) A} (hf : F * F = F)
    {U : Submodule A (I → A)} (he : cols F = paired U) :
    F.toBlocks₁₁ * F.toBlocks₁₁ = F.toBlocks₁₁ ∧ cols F.toBlocks₁₁ = U := by
  have hm (x) : F.toBlocks₁₁ *ᵥ x ∈ U := by
    rw [← block_apply]
    apply (mem_paired.mp (show F *ᵥ Sum.elim x 0 ∈ paired U from he ▸
      (show F *ᵥ Sum.elim x 0 ∈ cols F from ⟨_, rfl⟩))).1
  have hfix (x) (hx : x ∈ U) : F.toBlocks₁₁ *ᵥ x = x := by
    have hz := left_mem_paired.mpr hx
    rw [← he, mem_cols hf] at hz
    rw [← block_apply, hz]
    rfl
  constructor
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, hfix _ (hm _)]
  · refine le_antisymm ?_ (fun x hx => ⟨x, hfix x hx⟩)
    rintro _ ⟨x, rfl⟩
    exact hm x

end Double

section Equations

/-- Ideal of the entrywise equalities of two matrices. -/
def diffIdeal {A : Type u} [CommRing A] (M N : Matrix I I A) : Ideal A :=
  Ideal.span (Set.range fun ij : I × I => M ij.1 ij.2 - N ij.1 ij.2)

omit [Fintype I] [DecidableEq I] in
lemma diffIdeal_le_ker {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (M N : Matrix I I A) : diffIdeal M N ≤ RingHom.ker f ↔ M.map f = N.map f := by
  rw [diffIdeal, Ideal.span_le]
  constructor
  · intro h
    ext i j
    have he : f (M i j - N i j) = 0 := h (Set.mem_range_self (i, j))
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  · rintro h _ ⟨⟨i, j⟩, rfl⟩
    change f (M i j - N i j) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun X => X i j) h)

variable {k : Type u} [Field k] (T : Matrix I I k) {A B : CommAlgCat.{u} k}

lemma paired_iff_equations {F : Matrix (I ⊕ I) (I ⊕ I) A} (hf : F * F = F) :
    (∃ U : Point T A, cols F = paired U.val) ↔
      F.toBlocks₁₁ * F.toBlocks₁₁ = F.toBlocks₁₁ ∧
      F * doubled F.toBlocks₁₁ = doubled F.toBlocks₁₁ ∧
      doubled F.toBlocks₁₁ * F = F ∧
      F.toBlocks₁₁ * (T.map (algebraMap k A) * F.toBlocks₁₁) =
        T.map (algebraMap k A) * F.toBlocks₁₁ := by
  constructor
  · rintro ⟨U, he⟩
    obtain ⟨h, hu⟩ := block_projection hf he
    refine ⟨h, ?_⟩
    rw [← cols_le_iff hf, ← cols_le_iff (doubled_sq h), ← stable_cols_iff h,
      cols_doubled h, hu, he]
    exact ⟨le_rfl, le_rfl, U.property.2⟩
  · rintro ⟨h, h₁, h₂, hs⟩
    refine ⟨⟨cols F.toBlocks₁₁, projective_cols h, (stable_cols_iff h _).mpr hs⟩, ?_⟩
    change cols F = paired (cols F.toBlocks₁₁)
    rw [← cols_doubled h]
    exact le_antisymm ((cols_le_iff (doubled_sq h) _).mpr h₂) ((cols_le_iff hf _).mpr h₁)

lemma closed_paired (F : Matrix (I ⊕ I) (I ⊕ I) A) (hf : F * F = F) :
    ∃ J : Ideal A, ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      (∃ U : Point T B, cols (F.map f.hom.toRingHom) = paired U.val) ↔ ∀ a ∈ J, f a = 0 := by
  let E := F.toBlocks₁₁
  let D := doubled E
  let S := T.map (algebraMap k A)
  refine ⟨diffIdeal (E * E) E ⊔ (diffIdeal (F * D) D ⊔
    (diffIdeal (D * F) F ⊔ diffIdeal (E * (S * E)) (S * E))), ?_⟩
  intro B f
  have h : F.map f.hom.toRingHom * F.map f.hom.toRingHom = F.map f.hom.toRingHom := by
    rw [← Matrix.map_mul, hf]
  rw [paired_iff_equations T h]
  change _ ↔ _ ≤ RingHom.ker f.hom.toRingHom
  simp only [sup_le_iff, diffIdeal_le_ker, Matrix.map_mul, D, E, S, map_doubled, change_matrix]
  rfl

lemma closed_bounds (W V : Set I) (U : Point T A) :
    ∃ J : Ideal A, ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      (coord B W ≤ (map T f U).val ∧ (map T f U).val ≤ coord B V) ↔ ∀ a ∈ J, f a = 0 := by
  obtain ⟨E, hE, he⟩ := exists_projection U.val U.property.1
  refine ⟨diffIdeal (E * mask A W) (mask A W) ⊔ diffIdeal (mask A V * E) E, ?_⟩
  intro B f
  have h : E.map f.hom.toRingHom * E.map f.hom.toRingHom = E.map f.hom.toRingHom := by
    rw [← Matrix.map_mul, hE]
  rw [map_val, he, extend_cols, ← cols_mask, ← cols_mask, cols_le_iff h, cols_le_iff (mask_sq _ _)]
  change _ ↔ _ ≤ RingHom.ker f.hom.toRingHom
  simp only [sup_le_iff, diffIdeal_le_ker, Matrix.map_mul, map_mask]

end Equations

section Embedding

variable {k : Type u} [Field k] {A B : CommAlgCat.{u} k}

/-- Ambient quotient Grassmannian, with one copy of each coordinate and its dual. -/
abbrev Ambient (I : Type) [Fintype I] (A : CommAlgCat.{u} k) :=
  Module.Grassmannian A (A ⊗[k] (I ⊕ I → k)) (Fintype.card I)

abbrev coordinates (I : Type) [Fintype I] [DecidableEq I] (A : CommAlgCat.{u} k) :
    A ⊗[k] (I ⊕ I → k) ≃ₗ[A] (I ⊕ I → A) := piScalarRight k A A (I ⊕ I)

/-- An ambient point written in the standard coordinates. -/
def underlying (P : Ambient I A) : Submodule A (I ⊕ I → A) :=
  P.toSubmodule.map (coordinates I A).toLinearMap

lemma underlying_projective (P : Ambient I A) :
    Module.Projective A ((I ⊕ I → A) ⧸ underlying P) :=
  (FlagLocus.transport (coordinates I A) P).projective_quotient

lemma coordinates_natural (f : A ⟶ B) (z : A ⊗[k] (I ⊕ I → k)) :
    coordinates I B (f.hom.toLinearMap.rTensor _ z) = f.hom.toRingHom ∘ coordinates I A z := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [LinearMap.rTensor_tmul, coordinates, piScalarRight_apply, piScalarRightHom_tmul]
    funext i
    simp
  | add y z hy hz =>
    simp only [map_add, hy, hz]
    funext i
    simp

lemma underlying_natural (f : A ⟶ B) (P : Ambient I A) :
    underlying (A := B) (Module.Grassmannian.map f.hom P) = extend f.hom.toRingHom (underlying P) := by
  rw [underlying, map_toSubmodule_eq_span, Submodule.map_span, extend, underlying,
    Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun z _ => coordinates_natural f z

variable (T : Matrix I I k)

/-- The doubled point as a point of the quotient Grassmannian. -/
def embed (U : Point T A) : Ambient I A :=
  FlagLocus.transport (coordinates I A).symm
    { toSubmodule := paired U.val
      finite_quotient := inferInstance
      projective_quotient := paired_projective U.val U.property.1
      rankAtStalk_eq := paired_rank U.val U.property.1 }

lemma embed_eq_iff (U : Point T A) (P : Ambient I A) :
    embed T U = P ↔ underlying P = paired U.val := by
  rw [show embed T U = P ↔ (embed T U).toSubmodule = P.toSubmodule from
    ⟨fun h => congrArg Module.Grassmannian.toSubmodule h, Module.Grassmannian.ext⟩]
  exact Submodule.map_symm_eq_iff (coordinates I A)

lemma underlying_embed (U : Point T A) : underlying (embed T U) = paired U.val :=
  (embed_eq_iff T U _).mp rfl

lemma embed_injective : Function.Injective (embed (A := A) T) := by
  intro U V h
  apply Subtype.ext
  apply paired_injective
  rw [← underlying_embed T U, ← underlying_embed T V, h]

lemma embed_natural (f : A ⟶ B) (U : Point T A) :
    embed T (map T f U) = Module.Grassmannian.map f.hom (embed T U) := by
  rw [embed_eq_iff, underlying_natural f, underlying_embed, extend_paired _ _ U.property.1, map_val]

lemma closed_embed (P : Ambient I A) :
    ∃ J : Ideal A, ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      Module.Grassmannian.map f.hom P ∈ Set.range (embed (A := B) T) ↔ ∀ a ∈ J, f a = 0 := by
  obtain ⟨F, hf, he⟩ := exists_projection _ (underlying_projective P)
  obtain ⟨J, hJ⟩ := closed_paired T F hf
  refine ⟨J, fun B f => ?_⟩
  simp only [Set.mem_range, embed_eq_iff, underlying_natural f, he, extend_cols, hJ B f]

end Embedding

section Representation

variable {k : Type u} [Field k]

/-- The ideal criterion for affine tests bundled as objects of `CommAlgCat`. -/
private lemma closedCriterion
    (F : CommAlgCat.{u} k → Type u)
    (act : ∀ {A B : CommAlgCat.{u} k}, (A ⟶ B) → F A → F B)
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (pt : ∀ A, F A ≃ Test p A)
    (hnat : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (U : F A),
      (pt B (act f U)).val = Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (pt A U).val)
    (W : ∀ A, F A → Prop)
    (hW : ∀ (A : CommAlgCat.{u} k) (U : F A), ∃ J : Ideal A,
      ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B), W B (act f U) ↔ ∀ a ∈ J, f a = 0) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ X), IsClosedImmersion j ∧
      ∃ e : ∀ A, {U : F A // W A U} ≃ Test (j ≫ p) A,
        ∀ (A : CommAlgCat.{u} k) (U : {U : F A // W A U}),
          (e A U).val ≫ j = (pt A U.val).val := by
  obtain ⟨Y, j, e, hj, he⟩ := Scheme.exists_isClosedImmersion_represents_of_forall_exists_ideal k
    (fun A _ _ => F (CommAlgCat.of k A))
    (fun _ _ _ _ _ _ f => act (CommAlgCat.ofHom f)) X p
    (fun A _ _ => pt (CommAlgCat.of k A))
    (fun _ _ _ _ _ _ f => hnat (CommAlgCat.ofHom f))
    (fun A _ _ => W (CommAlgCat.of k A)) (by
      intro A _ _ U
      obtain ⟨J, hJ⟩ := hW (CommAlgCat.of k A) U
      exact ⟨J, fun B _ _ f => hJ (CommAlgCat.of k B) (CommAlgCat.ofHom f)⟩)
  exact ⟨Y, j, hj, fun A => e A, fun A => he A⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The scheme of invariant summands and all its coordinate intervals are projective. -/
theorem projective : ProjectiveStatement.{u} := by
  intro k _ I _ _ T
  obtain ⟨Gr, p, pt, hnat, m, ι, hι, hπ⟩ :=
    Module.Grassmannian.exists_scheme_represents_and_isClosedImmersion_toProjSpace k
      (I ⊕ I → k) (Fintype.card I)
  obtain ⟨X, i, hi, e, he⟩ := closedCriterion (Ambient (k := k) I)
    (fun f => Module.Grassmannian.map f.hom) p (fun A => pt A)
    (fun {A B} f => hnat A B f.hom) (fun A => Set.range (embed (A := A) T))
    (fun _ => closed_embed T)
  let s : ∀ A : CommAlgCat.{u} k, Point T A ≃ Test (i ≫ p) A := fun A =>
    (Equiv.ofInjective _ (embed_injective T)).trans (e A)
  have hsi (A : CommAlgCat.{u} k) (U : Point T A) :
      (s A U).val ≫ i = (pt A (embed T U)).val := he A _
  have hs {A B : CommAlgCat.{u} k} (f : A ⟶ B) (U : Point T A) :
      (s B (map T f U)).val = Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (s A U).val := by
    rw [← cancel_mono i, Category.assoc, hsi, hsi, embed_natural]
    exact hnat A B f.hom (embed T U)
  refine ⟨X, i ≫ p, s, hs, ⟨m, i ≫ ι, inferInstance, by rw [Category.assoc, hπ]⟩, ?_⟩
  intro W V
  obtain ⟨Y, j, hj, b, hb⟩ := closedCriterion (Point T) (fun f => map T f) (i ≫ p) s hs
    (fun A U => coord A W ≤ U.val ∧ U.val ≤ coord A V) (fun _ => closed_bounds T W V)
  refine ⟨Y, j, hj, b, ?_, hb⟩
  intro A B f U
  rw [← cancel_mono j, Category.assoc, hb, hb]
  exact hs f U.val

end Representation

end Langlands.Grassmannian.InvariantSummand
