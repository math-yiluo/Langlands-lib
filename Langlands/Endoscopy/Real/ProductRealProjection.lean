import Langlands.Endoscopy.Real.ProductRealAngularTrace

/-! # Even angular part of the total standard trace -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix CM Blocks Cartan

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {m n : ℕ}
  {α : LRep .archimedean RealWeil m} {β : LRep .archimedean RealWeil n}

/-- Restriction of a real standard sum to the circle, counting Arthur dimensions. -/
def sumCircleTrace (x : RealSum) (z : Circle) : ℂ :=
  (x.map fun b => (b.n : ℕ) • weilCircleTrace (Quotient.out b.label) z).sum

/-- Projection onto even angular exponents. -/
def evenCircleTrace (f : Circle → ℂ) (z : Circle) : ℂ := (f z + f (-z)) / 2

theorem evenCircleTrace_add {f g : Circle → ℂ} (hf : ∀ z, f (-z) = -f z)
    (hg : ∀ z, g (-z) = g z) : evenCircleTrace (f + g) = g := by
  funext z
  rw [evenCircleTrace, Pi.add_apply, Pi.add_apply, hf, hg]
  ring

theorem sumCircleTrace_representatives (ρ : ∀ i : s.I, LRep .archimedean RealWeil (s.rank i))
    (z : Circle) :
    sumCircleTrace (assemble (s := s) (C := RealLabels) (fun i => lClassOf (ρ i))) z =
      ∑ i, weilCircleTrace (ρ i) z := by
  rw [sumCircleTrace, assemble, Multiset.map_map]
  change ∑ i, (1 : ℕ) • weilCircleTrace (Quotient.out (lClassOf (ρ i))) z = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_smul]
  exact congrFun (weilCircleTrace_congr (γ := ρ i) (Quotient.out_eq _)) z

private theorem reindex_trace {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (M : Matrix J J ℂ) : trace (M.submatrix e e) = trace M :=
  Fintype.sum_equiv e _ _ fun _ => rfl

theorem Presents.sumCircleTrace_eq {ξ : RealWeil →* ℂˣ} (h : Presents s x α β ξ)
    (hξ : ∀ z : Circle, ξ (RealWeil.ofComplex (Circle.toUnits z)) = 1) :
    sumCircleTrace x = weilCircleTrace α + weilCircleTrace β := by
  obtain ⟨ρ,r,rfl,h⟩ := h
  funext z
  let t := RealWeil.ofComplex (Circle.toUnits z)
  have he := congrArg trace (h t)
  rw [reindex_trace r, trace_blockDiagonal', ← reindex_trace finSumFinEquiv,
    standardMap_blocks, show ξ t = 1 from hξ z, map_one, one_mul] at he
  rw [sumCircleTrace_representatives, Pi.add_apply]
  refine he.symm.trans ?_
  simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  rfl

namespace Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
  {ρ : ∀ i, LRep .archimedean RealWeil (d i)} {e : Fin n ≃ Σ i, Fin (d i)}

theorem Assembled.weilCircleTrace_sum (h : Assembled ρ e β) (z : Circle) :
    weilCircleTrace β z = ∑ i, weilCircleTrace (ρ i) z := by
  unfold weilCircleTrace
  rw [h, matrix, reindex_trace e, trace_blockDiagonal']

end Blocks

private theorem trace_angular (l : ℕ) (z : Circle) :
    weilCircleTrace (RealPlane.parameter (RealPlane.angular l)) z =
      (z : ℂ) ^ l + ((z : ℂ) ^ l)⁻¹ := by
  change trace (RealPlane.gl (RealPlane.angular l) (RealWeil.ofComplex (Circle.toUnits z))).val = _
  rw [RealPlane.gl_complex, trace_fin_two_of, RealPlane.angular_star, Units.val_inv_eq_inv_val,
    RealPlane.angular_apply]
  change ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ l + (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ l)⁻¹ = _
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

variable {r : Fin m ≃ SIndex s} {q : Fin n ≃ OIndex s}

theorem Blocks.Assembled.odd_circle
    (h : Assembled (fun i : Symplectic s => rowRep (s.kind i.1) (k i.1)) r α)
    (hx : Discrete D x k) (z : Circle) : weilCircleTrace α (-z) = -weilCircleTrace α z := by
  rw [h.weilCircleTrace_sum, h.weilCircleTrace_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := hx.weights i.1
  rw [i.2, Kind.Weight] at hw
  rw [i.2]
  change weilCircleTrace (RealPlane.parameter (RealPlane.angular (k i.1))) (-z) =
    -weilCircleTrace (RealPlane.parameter (RealPlane.angular (k i.1))) z
  rw [trace_angular, trace_angular, Circle.coe_neg, hw.neg_pow, inv_neg]
  ring

theorem Blocks.Assembled.even_circle
    (h : Assembled (fun i : OrthogonalSide s => rowRep (s.kind i.1) (k i.1)) q β)
    (hx : Discrete D x k) (z : Circle) : weilCircleTrace β (-z) = weilCircleTrace β z := by
  rw [h.weilCircleTrace_sum, h.weilCircleTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := hx.weights i.1
  cases hi : s.kind i.1 with
  | symplectic => exact (i.2 hi).elim
  | line ε => rfl
  | orthogonal =>
    rw [hi, Kind.Weight] at hw
    change weilCircleTrace (RealPlane.parameter (RealPlane.angular (k i.1))) (-z) =
      weilCircleTrace (RealPlane.parameter (RealPlane.angular (k i.1))) z
    rw [trace_angular, trace_angular, Circle.coe_neg, hw.2.neg_pow]

theorem Discrete.assembled (hx : Discrete D x k) (r : Fin m ≃ SIndex s) (q : Fin n ≃ OIndex s) :
    ∃ (α : LRep .archimedean RealWeil m) (β : LRep .archimedean RealWeil n),
      Assembled (fun i : Symplectic s => rowRep (s.kind i.1) (k i.1)) r α ∧
      Assembled (fun i : OrthogonalSide s => rowRep (s.kind i.1) (k i.1)) q β ∧ Presents s x α β 1 := by
  let ρ := fun i : s.I => rowRep (s.kind i) (k i)
  obtain ⟨α, ha⟩ := exists_assembled directSumL (fun i : Symplectic s => ρ i.1) r
  obtain ⟨β, hb⟩ := exists_assembled directSumL (fun i : OrthogonalSide s => ρ i.1) q
  refine ⟨α, β, ha, hb, ?_⟩
  have he : realRows s k = fun i => lClassOf (ρ i) := funext fun i => (rowRep_class _ _).symm
  rw [(weightModel_iff _ _ _).mp hx.weightModel, realSum, he]
  exact presents_of_assembled ρ ha hb

theorem Discrete.evenCircleTrace_iff (hx : Discrete D x k) (e : Index s → ℤ) :
    circleTrace e = evenCircleTrace (sumCircleTrace x) ↔ SignedSpectrum x e := by
  obtain ⟨α,β,ha,hb,hp⟩ := hx.assembled (enumerateS s) (Fintype.equivFin (OIndex s)).symm
  rw [hp.sumCircleTrace_eq (fun _ => rfl), evenCircleTrace_add (ha.odd_circle hx) (hb.even_circle hx),
    hb.circleTrace_iff hx]

theorem Presents.evenCircleTrace_iff {ξ : RealWeil →* ℂˣ} (h : Presents s x α β ξ)
    (hξ : ∀ z : Circle, ξ (RealWeil.ofComplex (Circle.toUnits z)) = 1)
    (hx : Discrete D x k) (e : Index s → ℤ) :
    circleTrace e = evenCircleTrace (weilCircleTrace α + weilCircleTrace β) ↔ SignedSpectrum x e := by
  rw [← h.sumCircleTrace_eq hξ, hx.evenCircleTrace_iff]

end Langlands.Endoscopy.Real.ProductGlobalization
