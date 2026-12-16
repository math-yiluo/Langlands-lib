import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement
import Langlands.Endoscopy.Real.EvenParameterCentralizerProof
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Langlands.Endoscopy.Packet.EvenComparison
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Centralizer and stability of a multiplicity-free orthogonal image -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Parameter Multiplicative
open scoped Classical

universe u v

namespace OrthogonalBlocks

variable {Γ : Type u} [Group Γ] {m : ℕ} {ρ : Γ →* full m (1 : ℂˣ)}
  {ι : Type v} [Fintype ι] (D : OrthogonalBlocks ρ ι)

private abbrev V (i : ι) := Fin (D.dim i) → ℂ

private def incl (i : ι) : D.V i →ₗ[ℂ] Space m ℂ :=
  D.coord.symm.toLinearMap ∘ₗ LinearMap.single ℂ D.V i

private lemma coord_incl (i : ι) (y : D.V i) : D.coord (D.incl i y) = Pi.single i y :=
  D.coord.apply_symm_apply _

private lemma sum_incl (x : Space m ℂ) : ∑ i, D.incl i (D.coord x i) = x := by
  apply D.coord.injective
  rw [map_sum]
  simp only [coord_incl]
  exact LinearMap.sum_single_apply D.V (D.coord x)

private lemma incl_action (i : ι) (γ : Γ) (y : D.V i) :
    D.incl i (columnRep (D.block i) γ y) = (ρ γ).val (D.incl i y) := by
  apply D.coord.injective
  funext j
  rw [D.equivariant, coord_incl, coord_incl]
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- Every equivariant map to a block is a scalar multiple of the projection. -/
private lemma schur (i : ι) (T : Space m ℂ →ₗ[ℂ] D.V i)
    (hT : ∀ γ x, T ((ρ γ).val x) = columnRep (D.block i) γ (T x)) :
    ∃ c : ℂ, ∀ x, T x = c • D.coord x i := by
  let f (j : ι) : (columnRep (D.block j)).IntertwiningMap (columnRep (D.block i)) :=
    ⟨T ∘ₗ D.incl j, fun γ => LinearMap.ext fun y => by
      change T (D.incl j (columnRep (D.block j) γ y)) = _
      rw [incl_action, hT]
      rfl⟩
  have := D.irreducible i
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := columnRep (D.block i))).surjective (f i)
  refine ⟨c, fun x => ?_⟩
  calc
    T x = ∑ j, f j (D.coord x j) := by
      conv => lhs; rw [← D.sum_incl x, map_sum]
      rfl
    _ = f i (D.coord x i) := by
      apply Fintype.sum_eq_single i
      intro j hji
      have := D.irreducible j
      have := D.distinct j i hji
      rw [Subsingleton.elim (f j) 0]
      rfl
    _ = c • D.coord x i := by rw [← hc]; rfl

/-- The standard orthogonal form, with the trivial involution written as bilinearity. -/
private def B (m : ℕ) : LinearMap.BilinForm ℂ (Space m ℂ) :=
  let b := form m (1 : ℂˣ)
  LinearMap.mk₂ ℂ b b.map_add_left b.map_smul_left b.map_add_right (fun a x y => by
    change b x (a • y) = a * b x y
    rw [b.map_smul_right, mul_comm]
    rfl)

private lemma invariant (g : full m (1 : ℂˣ)) (x y : Space m ℂ) :
    B m (g.val x) (g.val y) = B m x y := g.property x y

/-- Pairing against block `i` sees only the `i`-th coordinate of the first input. -/
private lemma pair_block (i : ι) :
    ∃ L : LinearMap.BilinForm ℂ (D.V i), ∀ x y, B m x (D.incl i y) = L (D.coord x i) y := by
  obtain ⟨_, b, ⟨hb, hi⟩, _⟩ := D.parity i
  let e := b.toDual hb
  let P : Space m ℂ →ₗ[ℂ] Module.Dual ℂ (D.V i) := (D.incl i).dualMap ∘ₗ B m
  let T := e.symm.toLinearMap ∘ₗ P
  have hpair (x y) : b (T x) y = B m x (D.incl i y) :=
    DFunLike.congr_fun (e.apply_symm_apply (P x)) y
  have hT (γ x) : T ((ρ γ).val x) = columnRep (D.block i) γ (T x) := by
    apply e.injective
    apply LinearMap.ext
    intro y
    let R := columnRep (D.block i)
    obtain ⟨z, rfl⟩ : ∃ z, R γ z = y := by
      refine ⟨R γ⁻¹ y, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    change b (T ((ρ γ).val x)) (columnRep (D.block i) γ z) = b (R γ (T x)) (R γ z)
    rw [hpair, incl_action, invariant, ← hpair]
    exact (hi γ (T x) z).symm
  obtain ⟨c, hc⟩ := D.schur i T hT
  refine ⟨c • b, fun x y => ?_⟩
  rw [← hpair, hc, map_smul]
  rfl

private lemma diagonal_isometry (g : Space m ℂ ≃ₗ[ℂ] Space m ℂ) (c : ι → ℂ)
    (hg : ∀ x i, D.coord (g x) i = c i • D.coord x i) :
    g ∈ full m (1 : ℂˣ) ↔ ∀ i, c i ^ 2 = 1 := by
  have h (x i y) : B m (g x) (g (D.incl i y)) = c i ^ 2 * B m x (D.incl i y) := by
    obtain ⟨L, hL⟩ := D.pair_block i
    have hi : g (D.incl i y) = D.incl i (c i • y) := by
      apply D.coord.injective
      funext j
      rw [hg, coord_incl, coord_incl]
      by_cases hji : j = i
      · subst j
        simp
      · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, smul_zero]
    rw [hi, hL, hL, hg, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      pow_two, mul_assoc]
  constructor
  · intro hg' i
    let k : Fin (D.dim i) := ⟨0, D.pos i⟩
    have hex : ∃ x, B m x (D.incl i 1) ≠ 0 := by
      by_contra! hz
      have hi : D.incl i 1 = 0 := (form_nondegenerate m (1 : ℂˣ)).eq_zero_of_right hz
      have he := congrArg D.coord hi
      rw [coord_incl, map_zero] at he
      have he' := congrFun (congrFun he i) k
      simp at he'
    obtain ⟨x, hx⟩ := hex
    apply mul_right_cancel₀ hx
    rw [← h, one_mul]
    exact hg' x _
  · intro hc x y
    change B m (g x) (g y) = B m x y
    rw [← D.sum_incl y, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h, hc, one_mul]

private lemma bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private def sign : Multiplicative (ZMod 2) ≃* ℤˣ where
  toFun a := if a.toAdd = 0 then 1 else -1
  invFun s := if s = 1 then ofAdd 0 else ofAdd 1
  left_inv a := by
    obtain ⟨a, rfl⟩ := ofAdd.surjective a
    rcases bits a with rfl | rfl <;> simp
  right_inv s := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := ofAdd.surjective a
    obtain ⟨b, rfl⟩ := ofAdd.surjective b
    rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero]

private def scalar (a : ZMod 2) : ℂ := ((sign (ofAdd a) : ℤ) : ℂ)

private lemma scalar_zero : scalar 0 = 1 := by simp [scalar]

private lemma sign_one : sign (ofAdd 1) = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : ℤˣ) else -1) = -1
  simp

private lemma scalar_one : scalar 1 = -1 := by simp [scalar, sign_one]

private lemma scalar_add (a b : ZMod 2) : scalar (a + b) = scalar a * scalar b := by
  simp [scalar]

private lemma scalar_sq (a : ZMod 2) : scalar a ^ 2 = 1 := by
  rw [pow_two, ← scalar_add, CharTwo.add_self_eq_zero, scalar_zero]

private lemma scalar_injective : Function.Injective scalar := by
  intro a b h
  exact ofAdd.injective (sign.injective (Units.ext (Int.cast_injective (α := ℂ) h)))

/-- Apply the prescribed signs in the supplied coordinates. -/
private def scale (a : A ι) : Module.End ℂ (Space m ℂ) :=
  D.coord.symm.toLinearMap ∘ₗ
    LinearMap.piMap (fun i => scalar (a i) • (LinearMap.id : Module.End ℂ (D.V i))) ∘ₗ
    D.coord.toLinearMap

private lemma coord_scale (a : A ι) (x i) : D.coord (D.scale a x) i = scalar (a i) • D.coord x i := by
  unfold scale
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private def signs (a : A ι) : fullParameterCentralizer ρ := by
  let g : Space m ℂ ≃ₗ[ℂ] Space m ℂ := LinearEquiv.ofInvolutive (D.scale a) (by
    intro x
    apply D.coord.injective
    funext i
    rw [coord_scale, coord_scale, smul_smul, ← pow_two, scalar_sq, one_smul])
  have hg : g ∈ full m (1 : ℂˣ) :=
    (D.diagonal_isometry g (fun i => scalar (a i)) (D.coord_scale a)).mpr fun i => scalar_sq _
  refine ⟨⟨g, hg⟩, ?_⟩
  rw [fullParameterCentralizer, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  refine fun γ => Subtype.ext (LinearEquiv.ext fun x => D.coord.injective ?_)
  funext i
  change D.coord ((ρ γ).val (D.scale a x)) i = D.coord (D.scale a ((ρ γ).val x)) i
  rw [D.equivariant, coord_scale, coord_scale, D.equivariant, map_smul]

private lemma coord_signs (a : A ι) (x i) :
    D.coord ((D.signs a).val.val x) i = scalar (a i) • D.coord x i := D.coord_scale a x i

private lemma signs_injective : Function.Injective D.signs := by
  intro a b hab
  funext i
  apply scalar_injective
  let x := D.coord.symm (fun _ => 1)
  have h := congrArg (fun g : fullParameterCentralizer ρ => D.coord (g.val.val x) i) hab
  change D.coord ((D.signs a).val.val x) i = D.coord ((D.signs b).val.val x) i at h
  rw [coord_signs, coord_signs, show D.coord x = _ from D.coord.apply_symm_apply _] at h
  simpa using congrFun h (⟨0, D.pos i⟩ : Fin (D.dim i))

private lemma signs_surjective : Function.Surjective D.signs := by
  intro g
  have commute (γ : Γ) (x : Space m ℂ) :
      g.val.val ((ρ γ).val x) = (ρ γ).val (g.val.val x) := by
    have h := Subgroup.mem_centralizer_iff.mp g.property _ (Set.mem_range_self γ)
    exact DFunLike.congr_fun (congrArg Subtype.val h.symm) x
  have diag (i : ι) : ∃ c : ℂ, ∀ x, D.coord (g.val.val x) i = c • D.coord x i := by
    apply D.schur i (LinearMap.proj i ∘ₗ D.coord.toLinearMap ∘ₗ g.val.val.toLinearMap)
    intro γ x
    change D.coord (g.val.val ((ρ γ).val x)) i = _
    rw [commute, D.equivariant]
    rfl
  choose c hc using diag
  have hs := (D.diagonal_isometry g.val.val c fun x i => hc i x).mp g.val.property
  have hex (i : ι) : ∃ a, scalar a = c i := by
    rcases sq_eq_one_iff.mp (hs i) with h | h
    · exact ⟨0, scalar_zero.trans h.symm⟩
    · exact ⟨1, scalar_one.trans h.symm⟩
  choose a ha using hex
  refine ⟨a, Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => D.coord.injective ?_))⟩
  funext i
  rw [coord_signs, ha, hc]

private def signEquiv : Multiplicative (A ι) ≃* fullParameterCentralizer ρ :=
  { Equiv.ofBijective (fun a : Multiplicative (A ι) => D.signs a.toAdd)
      ⟨D.signs_injective.comp toAdd.injective, D.signs_surjective.comp toAdd.surjective⟩ with
    map_mul' := by
      intro a b
      refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => D.coord.injective ?_))
      funext i
      change D.coord ((D.signs (a.toAdd + b.toAdd)).val.val x) i =
        D.coord ((D.signs a.toAdd).val.val ((D.signs b.toAdd).val.val x)) i
      rw [coord_signs, coord_signs, coord_signs, Pi.add_apply, scalar_add, mul_smul] }

private lemma signs_z (x : Space m ℂ) : (D.signs (z ι)).val.val x = -x := by
  apply D.coord.injective
  funext i
  rw [coord_signs, map_neg, Pi.neg_apply, z, scalar_one, neg_one_smul]

/-- On individual coordinates the matrix is diagonal, repeating a sign once for
    each coordinate in the corresponding block. -/
private lemma det_signs (a : A ι) :
    (det m (1 : ℂˣ) (D.signs a).val).val = ∏ i, scalar (a i) ^ D.dim i := by
  let e : Space m ℂ ≃ₗ[ℂ] ((Σ i, Fin (D.dim i)) → ℂ) := D.coord.trans
    (LinearEquiv.piCurry ℂ (fun (i : ι) (_ : Fin (D.dim i)) => ℂ)).symm
  let d : (Σ i, Fin (D.dim i)) → ℂ := fun k => scalar (a k.1)
  let f := (D.signs a).val.val.toLinearMap
  have he : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap = Matrix.toLin' (Matrix.diagonal d) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    funext k
    rw [Matrix.mulVec_diagonal]
    exact congrFun (D.coord_signs a x k.1) k.2
  change (LinearEquiv.det (D.signs a).val.val).val = _
  rw [LinearEquiv.coe_det, ← LinearMap.det_conj f e, he, LinearMap.det_toLin',
    Matrix.det_diagonal, Fintype.prod_sigma]
  simp [d]

private lemma component_signs (a : A ι) :
    parameterComponent ρ (D.signs a) = sign (ofAdd (D.family.det a)) := by
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [← (evenParameterCentralizer ρ).1, D.det_signs]
  change _ = ((sign (ofAdd (∑ i, a i * (D.dim i : ZMod 2))) : ℤ) : ℂ)
  rw [ofAdd_sum, map_prod, Units.coe_prod, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm (a i), ← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, Int.cast_pow]
  rfl

private lemma special_signs (a : A ι) : (D.signs a).val ∈ special m (1 : ℂˣ) ↔ a ∈ D.family.plus := by
  rw [mem_special_iff, matrix_det, (evenParameterCentralizer ρ).1, component_signs]
  change scalar (D.family.det a) = 1 ↔ D.family.det a = 0
  rw [← scalar_zero, scalar_injective.eq_iff]

private lemma det_z : D.family.det (z ι) = 0 := by
  have h := D.coord.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at h
  simp only [Index, Half, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
    Module.finrank_pi] at h
  change (∑ i, (1 : ZMod 2) * (D.dim i : ZMod 2)) = 0
  simp only [one_mul, ← Nat.cast_sum, ← h, Nat.cast_add, CharTwo.add_self_eq_zero]

private lemma relations_eq_bot : D.family.relations = ⊥ := by
  apply Submodule.span_eq_bot.mpr
  rintro _ ⟨i, j, hij, rfl⟩
  change i = j at hij
  subst j
  funext k
  exact CharTwo.add_self_eq_zero (Packet.e i k)

private lemma stable_iff : HasStableOrthogonalClass ρ ↔ ∃ i, Odd (D.dim i) := by
  rw [← (evenParameterCentralizer ρ).2.2.1]
  refine Iff.trans ?_ (evenComparison D.family D.det_z).2
  constructor
  · intro h a
    obtain ⟨g, hg⟩ := h (sign (ofAdd a))
    obtain ⟨b, rfl⟩ := D.signs_surjective g
    rw [component_signs] at hg
    exact ⟨D.family.centralRelations.mkQ b, ofAdd.injective (sign.injective hg)⟩
  · intro h s
    obtain ⟨t, rfl⟩ := sign.surjective s
    obtain ⟨a, rfl⟩ := ofAdd.surjective t
    obtain ⟨y, hy⟩ := h a
    obtain ⟨b, rfl⟩ := D.family.centralRelations.mkQ_surjective y
    change D.family.det b = a at hy
    exact ⟨D.signs b, by rw [component_signs, hy]⟩

end OrthogonalBlocks

/-- Distinct irreducible orthogonal summands give independent signs. A negative
    determinant occurs precisely when at least one summand has odd dimension. -/
theorem orthogonalBlockCentralizer : OrthogonalBlockCentralizerStatement.{u, v} := by
  intro Γ _ m ρ ι _ D
  have hf : Finite (fullParameterCentralizer ρ) := Finite.of_surjective _ D.signs_surjective
  obtain ⟨e, _⟩ := (evenParameterCentralizer ρ).2.1
  have hs : Finite (specialParameterCentralizer ρ) := Finite.of_equiv _ e.symm.toEquiv
  exact ⟨D.det_z, D.relations_eq_bot, hf, hs, D.stable_iff, OrthogonalBlocks.sign, D.signEquiv,
    OrthogonalBlocks.sign_one, D.coord_signs, D.component_signs, D.special_signs, D.signs_z⟩

end Langlands.Endoscopy.Real
