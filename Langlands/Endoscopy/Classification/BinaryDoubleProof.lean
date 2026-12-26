import Langlands.Endoscopy.Classification.BinaryDouble
import Langlands.Representation.Aubert.Twisted.IndexTwoPieces
import Langlands.Representation.IrreducibleLine
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Splitting induction of an invariant binary character -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Aubert.Twisted Langlands.Induction LocalGroup

universe g r o
namespace BinaryDouble

variable (H : LocalGroup.{g}) (D : IndexTwo H.identity.toSubgroup)
    (χ : H.identity.toSubgroup →* ℂˣ)

private theorem square (b : Bool) : reflectionSign b * reflectionSign b = 1 := by
  cases b <;> simp [reflectionSign]

private theorem getExtension (ho : IsOpen (χ.ker : Set H.identity.toSubgroup))
    (hi : ∀ t, χ (D.conjugation t) = χ t) (b : Bool) :
    ∃ j : H.Irr.{g,r}, H.BinaryExtension D χ j (reflectionSign b) := by
  let ρ := twist χ (Representation.trivial ℂ H.identity.toSubgroup (ULift.{r} ℂ))
  let E : ULift.{r} ℂ →ₗ[ℂ] ULift.{r} ℂ := reflectionSign b • LinearMap.id
  have hE (t : H.identity.toSubgroup) (v : ULift.{r} ℂ) :
      E (ρ t v) = ρ (D.conjugation t) (E v) := by
    change reflectionSign b • ((χ t : ℂ) • v) = (χ (D.conjugation t) : ℂ) • (reflectionSign b • v)
    rw [hi, smul_comm]
  have hEE (v : ULift.{r} ℂ) : E (E v) = v := by
    change reflectionSign b • (reflectionSign b • v) = v
    rw [smul_smul, square, one_smul]
  have hs : IsSmooth ρ := by
    intro v
    refine ⟨⟨χ.ker, ho⟩, ?_⟩
    intro k
    change (χ k.val : ℂ) • v = v
    have hk : χ k.val = 1 := k.property
    rw [hk, Units.val_one, one_smul]
  let π := D.extend ρ E hE hEE
  have sm : IsSmooth π := D.extend_isSmooth ρ E hE hEE H.identity.isOpen hs
  let P := Langlands.SmoothRep.of π sm
  have irr : P.IsIrreducible := by
    apply Representation.isIrreducible_of_complex_finrank_eq_one π
    rw [(ULift.moduleEquiv : ULift.{r} ℂ ≃ₗ[ℂ] ℂ).finrank_eq, Module.finrank_self]
  let c := SmoothRep.irreducibleIsoClass P irr
  obtain ⟨hr, he⟩ := c.exists_eq.choose_spec
  obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hr irr).mp he
  have ha : IsAdmissible π := ⟨sm, fun _ => inferInstance⟩
  let j : H.Irr := ⟨c, isAdmissible_of_equiv e.symm ha⟩
  refine ⟨j, ⟨e.toLinearEquiv.trans ULift.moduleEquiv⟩, ?_, ?_⟩
  · intro t v
    apply e.toLinearEquiv.injective
    rw [map_smul]
    exact (LinearMap.congr_fun (e.isIntertwining' t.val) v).trans
      (D.extend_apply_of_mem ρ E hE hEE t _)
  · intro v
    apply e.toLinearEquiv.injective
    rw [map_smul]
    exact (LinearMap.congr_fun (e.isIntertwining' D.ε) v).trans
      (D.extend_epsilon ρ E hE hEE _)

private theorem labels (ho : IsOpen (χ.ker : Set H.identity.toSubgroup))
    (hi : ∀ t, χ (D.conjugation t) = χ t) :
    ∃ label : Bool → H.Irr.{g,r}, Function.Injective label ∧
      ∀ b, H.BinaryExtension D χ (label b) (reflectionSign b) := by
  choose label h using getExtension.{g,r} H D χ ho hi
  refine ⟨label, ?_, h⟩
  intro b c he
  have hc : H.BinaryExtension D χ (label b) (reflectionSign c) := he.symm ▸ h c
  obtain ⟨e⟩ := hc.1
  have hs := congrArg e (((h b).2.2 (e.symm 1)).symm.trans (hc.2.2 (e.symm 1)))
  simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] at hs
  cases b <;> cases c <;> first | rfl | norm_num [reflectionSign] at hs

abbrev Functions := SmoothFunctions H.identity.toSubgroup (characterRepresentation χ)

private def value (x : H.X) : Functions H χ →ₗ[ℂ] ℂ where
  toFun f := eval _ _ f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cov (t : H.identity.toSubgroup) (x : H.X) (f : Functions H χ) :
    value H χ (t.val * x) f = (χ t : ℂ) * value H χ x f := f.1.property t x

private theorem determines (f f' : Functions H χ)
    (h : value H χ 1 f = value H χ 1 f')
    (h' : value H χ D.ε f = value H χ D.ε f') : f = f' := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change value H χ x f = value H χ x f'
  have aux (t : H.identity.toSubgroup) (z : H.X)
      (hz : value H χ z f = value H χ z f') :
      value H χ (t.val * z) f = value H χ (t.val * z) f' := by
    rw [cov, cov, hz]
  rcases D.mem_or x with hx | hx
  · simpa only [mul_one] using aux ⟨x,hx⟩ 1 h
  · simpa only [D.mul_mul_self] using aux ⟨x * D.ε,hx⟩ D.ε h'

variable (j : H.Irr.{g,r}) (s : ℂ) (a : H.BinaryExtension D χ j s)
    (e : H.model j ≃ₗ[ℂ] ℂ)

private def embedAux (v : H.model j) : Functions H χ :=
  smoothFunctionOf _ _ (fun x => e ((H.model j).representation x v))
    (by
      intro t x
      rw [map_mul, Module.End.mul_apply, a.2.1, map_smul]
      rfl)
    (j.property.1 v).choose (by
      intro k x
      have hk : (H.model j).representation k.val v = v := (j.property.1 v).choose_spec k
      rw [map_mul, Module.End.mul_apply, hk])

private def embed :
    (H.model j).representation.IntertwiningMap (H.binaryInduced χ) where
  toLinearMap :=
    { toFun := embedAux H D χ j s a e
      map_add' v w := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change e ((H.model j).representation x (v + w)) =
          e ((H.model j).representation x v) + e ((H.model j).representation x w)
        rw [map_add, map_add]
      map_smul' c v := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change e ((H.model j).representation x (c • v)) =
          c • e ((H.model j).representation x v)
        rw [map_smul, map_smul] }
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change e ((H.model j).representation x ((H.model j).representation g v)) =
      e ((H.model j).representation (x * g) v)
    rw [map_mul, Module.End.mul_apply]

private theorem embed_one (v : H.model j) :
    value H χ 1 (embed H D χ j s a e v) = e v := by
  change e ((H.model j).representation 1 v) = e v
  rw [map_one]
  rfl

private theorem embed_eps (v : H.model j) :
    value H χ D.ε (embed H D χ j s a e v) = s * e v := by
  change e ((H.model j).representation D.ε v) = s * e v
  rw [a.2.2, map_smul, smul_eq_mul]

private def projAux : Functions H χ →ₗ[ℂ] H.model j :=
  e.symm.toLinearMap ∘ₗ ((2 : ℂ)⁻¹ • (value H χ 1 + s • value H χ D.ε))

private theorem projAux_eval (f : Functions H χ) :
    e (projAux H D χ j s e f) = (value H χ 1 f + s * value H χ D.ε f) / 2 := by
  change e (e.symm ((2 : ℂ)⁻¹ * (value H χ 1 f + s * value H χ D.ε f))) = _
  rw [LinearEquiv.apply_symm_apply, div_eq_mul_inv, mul_comm]

private def project (hi : ∀ t, χ (D.conjugation t) = χ t) (hs : s * s = 1) :
    (H.binaryInduced χ).IntertwiningMap (H.model j).representation where
  toLinearMap := projAux H D χ j s e
  isIntertwining' x := by
    apply LinearMap.ext
    intro f
    refine D.map_of_epsilon (H.binaryInduced χ) (H.model j).representation
      (projAux H D χ j s e) (fun t y => ?_) (fun y => ?_) x f
    · apply e.injective
      rw [a.2.1, map_smul, projAux_eval, projAux_eval, smul_eq_mul]
      change (value H χ (1 * t.val) y + s * value H χ (D.ε * t.val) y) / 2 = _
      have h₁ := cov H χ t 1 y
      rw [mul_one] at h₁
      have h₂ := cov H χ (D.conjugation t) D.ε y
      rw [hi, D.conjugation_apply, D.mul_mul_self] at h₂
      rw [one_mul, h₁, h₂]
      ring
    · apply e.injective
      rw [a.2.2, map_smul, projAux_eval, projAux_eval, smul_eq_mul]
      change (value H χ (1 * D.ε) y + s * value H χ (D.ε * D.ε) y) / 2 = _
      rw [one_mul, D.mul_self, ← mul_div_assoc, mul_add, ← mul_assoc, hs, one_mul, add_comm]

private theorem opposite (b c : Bool) (h : b ≠ c) :
    reflectionSign b * reflectionSign c = -1 := by
  cases b <;> cases c <;> simp_all [reflectionSign]

private theorem split (hi : ∀ t, χ (D.conjugation t) = χ t)
    {J : Type o} [Fintype J] (b : J ≃ Bool) (label : J → H.Irr.{g,r})
    (sign : J → ℂ) (hs : ∀ k, sign k = reflectionSign (b k))
    (ha : ∀ k, H.BinaryExtension D χ (label k) (sign k)) :
    H.BinaryDecomposition D χ label sign := by
  let E := fun k => Classical.choice (ha k).1
  have sq (k : J) : sign k * sign k = 1 := by rw [hs, square]
  let I := fun k => embed H D χ (label k) (sign k) (ha k) (E k)
  let P := fun k => project H D χ (label k) (sign k) (ha k) (E k) hi (sq k)
  have hP (k : J) (y : Functions H χ) :
      E k (P k y) = (value H χ 1 y + sign k * value H χ D.ε y) / 2 :=
    projAux_eval H D χ (label k) (sign k) (E k) y
  have hI₁ (k : J) (v : H.model (label k)) : value H χ 1 (I k v) = E k v :=
    embed_one H D χ (label k) (sign k) (ha k) (E k) v
  have hI₂ (k : J) (v : H.model (label k)) : value H χ D.ε (I k v) = sign k * E k v :=
    embed_eps H D χ (label k) (sign k) (ha k) (E k) v
  refine ⟨⟨I, P, ?_, ?_, ?_⟩, ?_⟩
  · intro k y
    apply (E k).injective
    rw [hP, hI₁, hI₂, ← mul_assoc, sq, one_mul]
    ring
  · intro k l hkl y
    apply (E k).injective
    have hneg : sign k * sign l = -1 := by
      rw [hs, hs, opposite _ _ (b.injective.ne hkl)]
    rw [map_zero, hP, hI₁, hI₂, ← mul_assoc, hneg]
    ring
  · intro y
    apply determines H D χ
    · rw [map_sum, ← Equiv.sum_comp b.symm, Fintype.sum_bool]
      simp only [hI₁, hP, hs, Equiv.apply_symm_apply, reflectionSign, Bool.false_eq_true,
        ↓reduceIte]
      ring
    · rw [map_sum, ← Equiv.sum_comp b.symm, Fintype.sum_bool]
      simp only [hI₂, hP, hs, Equiv.apply_symm_apply, reflectionSign, Bool.false_eq_true,
        ↓reduceIte]
      ring
  · intro k v x
    change E k ((H.model (label k)).representation (D.ε * x) v) =
      sign k * E k ((H.model (label k)).representation x v)
    rw [map_mul, Module.End.mul_apply, (ha k).2.2, map_smul, smul_eq_mul]

end BinaryDouble

theorem binaryDouble : BinaryDoubleStatement.{g,r,o} := by
  intro H D χ ho hi
  exact ⟨BinaryDouble.labels H D χ ho hi, fun b label sign hs ha =>
    BinaryDouble.split H D χ hi b label sign hs ha⟩

end Langlands.Endoscopy.Classification
