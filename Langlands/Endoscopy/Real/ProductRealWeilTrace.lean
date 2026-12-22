import Langlands.Endoscopy.Real.ProductRealFactors
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Langlands.Weil.CommutingSemisimplicityProof

/-! # Full real Weil traces and uniqueness of the two angular factors -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix CM

variable {s : Shape} {x : RealSum} {m n : ℕ}
  {α α' : LRep .archimedean RealWeil m} {β β' : LRep .archimedean RealWeil n}

/-- Matrix character on both components of the real Weil group. -/
def weilTrace (β : LRep .archimedean RealWeil n) (w : RealWeil) : ℂ := trace (β.val w).val

theorem weilTrace_congr (h : lClassOf β = lClassOf β') : weilTrace β = weilTrace β' := by
  obtain ⟨g,hg⟩ := Quotient.exact h
  change ComplexGL n at g
  funext w
  have he : g * β.val w = β'.val w * g := hg w
  have ht : β'.val w = g * β.val w * g⁻¹ := by rw [he, mul_inv_cancel_right]
  rw [weilTrace, weilTrace, ht, Units.val_mul, Units.val_mul, trace_units_conj]

theorem weilTrace_iff : weilTrace β = weilTrace β' ↔ lClassOf β = lClassOf β' := by
  refine ⟨fun h => ?_, weilTrace_congr⟩
  have hs (ρ : LRep .archimedean RealWeil n) : (columnRep ρ.val).IsSemisimpleRepresentation :=
    (commutingSemisimplicity.realWeil _).mpr fun z => ρ.property.1 (RealWeil.ofComplex z)
  have he : (columnRep β.val).character = (columnRep β'.val).character := by
    funext w
    change LinearMap.trace ℂ _ (toLin' (β.val w).val) = LinearMap.trace ℂ _ (toLin' (β'.val w).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact congrFun h w
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq (hs β) (hs β') he
  let g : ComplexGL n := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine Quotient.sound ⟨g, fun w => ?_⟩
  change g * β.val w = β'.val w * g
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' w)

/-- The trace of a real formal sum, counting Arthur dimensions. -/
def sumWeilTrace (x : RealSum) (w : RealWeil) : ℂ :=
  (x.map fun b => (b.n : ℕ) • weilTrace (Quotient.out b.label) w).sum

theorem sumWeilTrace_representatives (ρ : ∀ i : s.I, LRep .archimedean RealWeil (s.rank i))
    (w : RealWeil) :
    sumWeilTrace (assemble (s := s) (C := RealLabels) (fun i => lClassOf (ρ i))) w =
      ∑ i, weilTrace (ρ i) w := by
  rw [sumWeilTrace, assemble, Multiset.map_map]
  change ∑ i, (1 : ℕ) • weilTrace (Quotient.out (lClassOf (ρ i))) w = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_smul]
  exact congrFun (weilTrace_congr (β' := ρ i) (Quotient.out_eq _)) w

private theorem reindex_trace {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (M : Matrix J J ℂ) : trace (M.submatrix e e) = trace M :=
  Fintype.sum_equiv e _ _ fun _ => rfl

private theorem scalar_trace (u : ℂˣ) (g : ComplexGL n) :
    trace (GeneralLinear.scalar u * g).val = (u : ℂ) * trace g.val := by
  change trace (GeneralLinearGroup.scalar _ u * g).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul,
    trace_smul, smul_eq_mul]

theorem Presents.sumWeilTrace_eq {ξ : RealWeil →* ℂˣ} (h : Presents s x α β ξ) (w : RealWeil) :
    sumWeilTrace x w = weilTrace α w + (ξ w : ℂ) * weilTrace β w := by
  obtain ⟨ρ,r,rfl,h⟩ := h
  have he := congrArg trace (h w)
  rw [reindex_trace r, trace_blockDiagonal', ← reindex_trace finSumFinEquiv, standardMap_blocks] at he
  rw [sumWeilTrace_representatives]
  refine he.symm.trans ?_
  rw [weilTrace, weilTrace, ← scalar_trace]
  simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

private theorem involution_identity (M : Matrix (Fin n) (Fin n) ℂ) (hs : M * M = 1)
    (ht : trace M = trace (1 : Matrix (Fin n) (Fin n) ℂ)) : M = 1 := by
  let E := (2 : ℂ)⁻¹ • (1 - M)
  have hi : E * E = E := by
    have h : (1 - M) * (1 - M) = (2 : ℂ) • (1 - M) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hs, two_smul]; abel
    unfold E
    rw [smul_mul_assoc, mul_smul_comm, h, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have he : IsIdempotentElem (toLin' E) := by
    change toLinAlgEquiv' E * toLinAlgEquiv' E = toLinAlgEquiv' E
    rw [← map_mul, hi]
  have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he (by
    rw [trace_toLin'_eq, show E = _ from rfl, trace_smul, trace_sub, ht, sub_self, smul_zero])
  have h0 : E = 0 := toLin'.injective (hz.trans (map_zero _).symm)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))).symm

/-- The element in the complex subgroup at which angular parity is tested. -/
def minusOne : RealWeil := RealWeil.ofComplex (-1)

private theorem minusOne_sq : minusOne * minusOne = 1 := by
  rw [minusOne, ← map_mul, neg_one_mul, neg_neg, map_one]

private theorem at_minusOne (β : LRep .archimedean RealWeil n) :
    weilCircleTrace β (-1) = trace (β.val minusOne).val := by
  rw [weilCircleTrace, show Circle.toUnits (-1) = -1 from Units.ext rfl]; rfl

private theorem at_one (β : LRep .archimedean RealWeil n) :
    weilCircleTrace β 1 = trace (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [weilCircleTrace, map_one, map_one, map_one, Units.val_one]

theorem weilTrace_even (h : ∀ z, weilCircleTrace β (-z) = weilCircleTrace β z) (w : RealWeil) :
    weilTrace β (minusOne * w) = weilTrace β w := by
  have ht := h 1
  rw [at_minusOne, at_one] at ht
  have hs : (β.val minusOne).val * (β.val minusOne).val = 1 := by
    rw [← Units.val_mul, ← map_mul, minusOne_sq, map_one, Units.val_one]
  rw [weilTrace, map_mul, Units.val_mul, involution_identity _ hs ht, one_mul]; rfl

theorem weilTrace_odd (h : ∀ z, weilCircleTrace β (-z) = -weilCircleTrace β z) (w : RealWeil) :
    weilTrace β (minusOne * w) = -weilTrace β w := by
  have ht := h 1
  rw [at_minusOne, at_one] at ht
  have hs : -(β.val minusOne).val * -(β.val minusOne).val = 1 := by
    rw [neg_mul_neg, ← Units.val_mul, ← map_mul, minusOne_sq, map_one, Units.val_one]
  have he := involution_identity _ hs (by rw [trace_neg, ht, neg_neg])
  rw [weilTrace, map_mul, Units.val_mul, neg_eq_iff_eq_neg.mp he, neg_mul, one_mul, trace_neg]; rfl

theorem Presents.project {ξ : RealWeil →* ℂˣ} (h : Presents s x α β ξ)
    (hξ : ξ minusOne = 1) (ha : ∀ z, weilCircleTrace α (-z) = -weilCircleTrace α z)
    (hb : ∀ z, weilCircleTrace β (-z) = weilCircleTrace β z) (w : RealWeil) :
    (sumWeilTrace x w + sumWeilTrace x (minusOne * w)) / 2 = (ξ w : ℂ) * weilTrace β w := by
  rw [h.sumWeilTrace_eq, h.sumWeilTrace_eq, weilTrace_odd ha, weilTrace_even hb, map_mul, hξ, one_mul]
  ring

namespace AngularFactors

variable {α α' : LRep .archimedean RealWeil (2 * (s.NS / 2))}

theorem project (h : AngularFactors s x α β) (w : RealWeil) :
    (sumWeilTrace x w + sumWeilTrace x (minusOne * w)) / 2 =
      ((realMark s.eta w : ℂ) ^ (s.NO % 2)) * weilTrace β w := by
  rcases h.image with ⟨he,_,_,hp⟩ | ⟨ho,_,_,hp⟩
  · rw [hp.project rfl h.odd h.even, Nat.even_iff.mp he, pow_zero]; rfl
  · rw [hp.project rfl h.odd h.even, Nat.odd_iff.mp ho, pow_one]

theorem unique (h : AngularFactors s x α β) (h' : AngularFactors s x α' β') :
    lClassOf β = lClassOf β' := by
  apply weilTrace_iff.mp
  funext w
  exact mul_left_cancel₀ (pow_ne_zero _ (realMark s.eta w).ne_zero) ((h.project w).symm.trans (h'.project w))

theorem project_left (h : AngularFactors s x α β) (w : RealWeil) :
    (sumWeilTrace x w - sumWeilTrace x (minusOne * w)) / 2 = weilTrace α w := by
  have hn {ξ : RealWeil →* ℂˣ} (hp : Presents s x α β ξ) (he : ξ minusOne = 1) :
      (sumWeilTrace x w - sumWeilTrace x (minusOne * w)) / 2 = weilTrace α w := by
    rw [hp.sumWeilTrace_eq, hp.sumWeilTrace_eq, weilTrace_odd h.odd, weilTrace_even h.even,
      map_mul, he, one_mul]
    ring
  rcases h.image with ⟨_,_,_,hp⟩ | ⟨_,_,_,hp⟩ <;> exact hn hp rfl

theorem unique_left {n' : ℕ} {γ : LRep .archimedean RealWeil n'}
    (h : AngularFactors s x α β) (h' : AngularFactors s x α' γ) : lClassOf α = lClassOf α' :=
  weilTrace_iff.mp (funext fun w => (h.project_left w).symm.trans (h'.project_left w))

end AngularFactors

end Langlands.Endoscopy.Real.ProductGlobalization
