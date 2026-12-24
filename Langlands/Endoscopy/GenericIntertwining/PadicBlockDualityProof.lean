import Langlands.Endoscopy.GenericIntertwining.PadicBlockDuality
import Langlands.Endoscopy.Parameter.ConjugatePairing

/-! # Trace duality on the mixed and signed-square blocks -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Parameter ClassicalReflection Matrix
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

namespace ArtinBlocks

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {m n : ℕ}

open private Langlands.Endoscopy.Parameter.pairBidual from Langlands.Endoscopy.Parameter.ConjugatePairing

/-- Differentiate adjointness along the upper root subgroup to compare
monodromies. The two coordinate dimensions may be different expressions. -/
private theorem dual_of_adjoint
    (X : LRep .nonarchimedean (weilSubgroup F E) m)
    (Y : LRep .nonarchimedean (weilSubgroup F E) n)
    (B : (Fin m → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ))
    (h : ∀ t x y, B ((X.val t).val *ᵥ x) y = B x ((Y.val t⁻¹).val *ᵥ y)) :
    Nonempty (WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E X).dual
      (artinFactorPair.{u,v} F E Y)) := by
  let b : parameterSpace.{max u v} m ≃ₗ[ℂ] Module.Dual ℂ (parameterSpace.{max u v} n) :=
    ULift.moduleEquiv.trans (B.trans ULift.moduleEquiv.dualMap)
  refine ⟨(Langlands.Endoscopy.Parameter.pairBidual F E (geometricPair.{u,v} F E X)).symm.trans
    { representationEquiv := Representation.Equiv.mk b ?_
      comm_monodromy := ?_ }⟩
  · intro w
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change B ((X.val (w, (geometricNorm F E).diagonal w)).val *ᵥ x.down) y.down =
      B x.down ((Y.val (w⁻¹, (geometricNorm F E).diagonal w⁻¹)).val *ᵥ y.down)
    rw [map_inv (geometricNorm F E).diagonal]
    exact h _ _ _
  · refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change parameterSpace.{max u v} m at x
    change parameterSpace.{max u v} n at y
    let l := ((LinearMap.applyₗ y).comp b.toLinearMap).comp
      ((LinearMap.applyₗ x).comp (wdCoordinates.{max u v} m).toLinearMap)
    let r := (b x).comp ((LinearMap.applyₗ y).comp (wdCoordinates.{max u v} n).toLinearMap)
    have he (z : ℂ) : l (rootAction X z) = r (rootAction Y (-z)) := by
      have hinv : (deligneRoot z)⁻¹ = deligneRoot (-z) := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [deligneRoot, Matrix.mul_apply, Fin.sum_univ_two]
      have ht := h (1, deligneRoot z) x.down y.down
      rw [Prod.inv_mk, inv_one, hinv] at ht
      exact ht
    change l (deligneMonodromy X) = -r (deligneMonodromy Y)
    have hl := hasDerivAt_root_linear X l
    simp only [he] at hl
    apply hl.unique
    simpa only [Function.comp_def, Pi.neg_apply, mul_neg, mul_one] using!
      (HasDerivAt.comp 0 (h₂ := fun z => r (rootAction Y z))
        (h₂' := r (deligneMonodromy Y)) (by simpa using hasDerivAt_root_linear Y r)
        (hasDerivAt_id' (0 : ℂ)).neg)

private theorem mixed_dual (X : LRep .nonarchimedean (weilSubgroup F E) m)
    (Y : LRep .nonarchimedean (weilSubgroup F E) n) :
    Nonempty (WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E (mixedL X Y)).dual
      (artinFactorPair.{u,v} F E (mixedL Y X))) := by
  apply dual_of_adjoint F E (mixedL X Y) (mixedL Y X)
    ((flatten m n).symm.trans ((trDual (Fin m) (Fin n)).trans (flatten n m).symm.dualMap))
  intro t x y
  obtain ⟨P, rfl⟩ := (flatten m n).surjective x
  obtain ⟨Q, rfl⟩ := (flatten n m).surjective y
  rw [← flatten_mixed, ← flatten_mixed]
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
    trDual_apply]
  change trace ((X.val t).val * P * (Y.val t).inv * Q) =
    trace (P * ((Y.val t⁻¹).val * Q * (X.val t⁻¹).inv))
  rw [map_inv, map_inv]
  exact (trace_move P Q (X.val t).val (Y.val t).inv).symm

private theorem congr_comp {δ : ℂ} (g h : Sq (Fin m)) (A : square (Fin m) δ) :
    congrSquare g (congrSquare h A) = congrSquare (g * h) A := by
  apply Subtype.ext
  simp only [congrSquare, transpose_mul, Matrix.mul_assoc]

private def change_square (g : ComplexGL m) (δ : ℂ) :
    square (Fin m) δ ≃ₗ[ℂ] square (Fin m) δ where
  toFun := congrSquare g.val
  invFun := congrSquare g.inv
  left_inv := by
    intro x
    rw [congr_comp, g.inv_val]
    apply Subtype.ext
    simp [congrSquare]
  right_inv := by
    intro x
    rw [congr_comp, g.val_inv]
    apply Subtype.ext
    simp [congrSquare]
  map_add' := by
    intros
    apply Subtype.ext
    simp [congrSquare, Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intros
    apply Subtype.ext
    simp [congrSquare]

private theorem square_dual (δ : ℂ) (hδ : δ * δ = 1)
    (X Z : LRep .nonarchimedean (weilSubgroup F E) m) (hZ : lClassOf Z = lClassOf (dualL X)) :
    Nonempty (WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E (squareL δ X)).dual
      (artinFactorPair.{u,v} F E (squareL δ Z))) := by
  obtain ⟨g, hg⟩ : ∃ g : ComplexGL m, ∀ t, g * Z.val t = (dualL X).val t * g :=
    Quotient.exact hZ
  let e := squareCoords m δ
  apply dual_of_adjoint F E (squareL δ X) (squareL δ Z)
    (e.symm.trans ((squareDual (Fin m) hδ).trans (e.symm.trans (change_square g δ)).dualMap))
  intro t x y
  obtain ⟨P, rfl⟩ := (squareCoords m δ).surjective x
  obtain ⟨Q, rfl⟩ := (squareCoords m δ).surjective y
  rw [← squareL_act, ← squareL_act]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, squareDual_apply]
  change trace ((congrSquare (X.val t).val P).val * (congrSquare g.val Q).val) =
    trace (P.val * (congrSquare g.val (congrSquare (Z.val t⁻¹).val Q)).val)
  have ht : g.val * (Z.val t⁻¹).val = (X.val t).valᵀ * g.val := by
    have he : g.val * (Z.val t⁻¹).val = (X.val t⁻¹).invᵀ * g.val :=
      congrArg Units.val (hg t⁻¹)
    rw [map_inv X.val] at he
    exact he
  rw [congr_comp, ht, ← congr_comp]
  change trace ((X.val t).val * P.val * (X.val t).valᵀ * (congrSquare g.val Q).val) =
    trace (P.val * ((X.val t).valᵀ * (congrSquare g.val Q).val * (X.val t).valᵀᵀ))
  rw [transpose_transpose, trace_move]

private theorem opposite_weight {k : Kind} {L : Levi k n} {χ χ' : Weight n}
    (hr : χ - χ' ∈ restrictedCoroots L) : χ' - χ ∈ restrictedCoroots L := by
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hr
  refine Finset.mem_image.mpr ⟨-r, ?_, by rw [map_neg, he, neg_sub]⟩
  rcases Finset.mem_union.mp hr with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    rw [neg_neg]
    exact Finset.mem_union_left _ hs

end ArtinBlocks

open ArtinBlocks

theorem padicBlockDuality : PadicBlockDualityStatement.{u,v} := by
  intro p _ F
  refine ⟨fun E _ _ => mixed_dual F E, fun E _ => square_dual F E, ?_⟩
  intro k n L X pair hpair χ hχ χ' hχ' hn hr hz
  have h := hpair χ hχ χ' hχ' hn hr
  have h' := hpair χ' hχ' χ hχ (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm)
    (opposite_weight hr)
  rw [neg_sub]
  by_cases e : χ' = -χ
  · obtain ⟨Z, he, hd⟩ := hz e
    obtain ⟨f⟩ := h.2 e
    obtain ⟨g⟩ := h'.2 (by rw [e, neg_neg])
    have hδ : squareSign k * squareSign k = 1 := by cases k <;> norm_num [squareSign]
    obtain ⟨d⟩ := square_dual.{u,v} F (baseExtension F) _ hδ _ _ hd
    rw [he] at g
    exact ⟨(WeilDeligneRepresentation.dualEquiv f).symm.trans (d.trans g.symm)⟩
  · obtain ⟨f⟩ := h.1 e
    obtain ⟨g⟩ := h'.1 (fun he => e (by rw [he, neg_neg]))
    obtain ⟨d⟩ := mixed_dual.{u,v} F (baseExtension F) (X χ).2 (X χ').2
    exact ⟨(WeilDeligneRepresentation.dualEquiv f).symm.trans (d.trans g.symm)⟩

end Langlands.Endoscopy.GenericIntertwining
