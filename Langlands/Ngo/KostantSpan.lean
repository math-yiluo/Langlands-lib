import Langlands.Ngo.KostantDifferential

/-! # Spanning differential columns by descent on principal grade -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie
universe u
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A : Type u} [CommRing A] [Algebra k A] {κ : Type} [Fintype κ]
  (p : SplitPinning G)

private lemma span_centralizer (c : Module.Basis κ k (principalCentralizer p))
    (D : Additive (lieKernel G A) →ₗ[A] (κ → A)) (x : Additive (lieKernel G k))
    (hx : x ∈ principalCentralizer p) :
    D (extend A x) ∈ Submodule.span A (Set.range fun j => D (extend A (c j).val)) := by
  let w : principalCentralizer p := ⟨x, hx⟩
  refine (Submodule.mem_span_range_iff_exists_fun A).mpr
    ⟨fun i => algebraMap k A (c.repr w i), ?_⟩
  have h := congrArg (principalCentralizer p).subtype (c.sum_repr w)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at h
  change ∑ i, c.repr w i • (c i).val = x at h
  rw [← h]
  let E := lieKernelMapLinear G (Algebra.ofId k A)
  have hs : extend A (∑ i, c.repr w i • (c i).val) =
      ∑ i, E (c.repr w i • (c i).val) := map_sum E.toAddMonoidHom _ _
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E.map_smulₛₗ, D.map_smul]
  rfl

set_option maxHeartbeats 600000 in
private lemma span_toral (borel : PrincipalBorelStatement.{u}) (hc : GoodCharacteristic k p.base)
    (c : Module.Basis κ k (principalCentralizer p))
    (v : κ → Additive (lieKernel G k)) (hv : ∀ i, v i ∈ principalGrade p 0) (b : κ → A)
    (D : Additive (lieKernel G A) →ₗ[A] (κ → A))
    (ho : ∀ u : Additive (lieKernel G k),
      D (extend A ⁅u,principalMinus p⁆ + combine (fun i => ⁅u,v i⁆) b) = 0) :
    ∀ j, D (extend A (v j)) ∈ Submodule.span A (Set.range fun i => D (extend A (c i).val)) := by
  let S := Submodule.span A (Set.range fun i => D (extend A (c i).val))
  have claim (m n : ℕ) (hm : coxeterBound p.base < n + m)
      (x : Additive (lieKernel G k)) (hx : x ∈ principalGrade p n) : D (extend A x) ∈ S := by
    induction m generalizing n x with
    | zero =>
      rw [principalGrade_vanishes p n (by omega), Submodule.mem_bot] at hx
      rw [hx, extend, LinearMap.map_zero, D.map_zero]
      exact S.zero_mem
    | succ m ih =>
      have hd := ((borel k G p hc).2.2.2.2.2.2 n (by omega)).1
      rw [← hd] at hx
      obtain ⟨z, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      change D (extend A (⁅principalMinus p,u⁆ + y)) ∈ S
      have add (r s : Additive (lieKernel G k)) : extend A (r + s) = extend A r + extend A s :=
        LinearMap.map_add _ _ _
      rw [add, map_add]
      refine S.add_mem ?_ (span_centralizer p c D y hy.2)
      have he := ho u
      rw [map_add, ← lie_skew u (principalMinus p)] at he
      unfold extend at he
      rw [LinearMap.map_neg, D.map_neg, add_comm, ← sub_eq_add_neg, sub_eq_zero] at he
      rw [show D (extend A ⁅principalMinus p,u⁆) = _ from he.symm, combine, map_sum]
      refine S.sum_mem fun i _ => ?_
      rw [map_smul]
      apply S.smul_mem
      apply ih (n + 1) (by omega)
      have h := lie_mem_principalGrade p hu (hv i)
      rw [add_zero] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
  intro j
  apply claim (coxeterBound p.base + 1) 0 (by omega)
  exact hv j

section Matrix

variable [DecidableEq κ]

private lemma det_ne_of_span (V : Type*) [AddCommGroup V] [Module A V]
    (D : V →ₗ[A] (κ → A)) (c v : κ → V)
    (hs : ∀ j, D (v j) ∈ Submodule.span A (Set.range fun i => D (c i)))
    (hv : (Matrix.of fun i j => D (v j) i).det ≠ 0) :
    (Matrix.of fun i j => D (c j) i).det ≠ 0 := by
  choose b hb using fun j => (Submodule.mem_span_range_iff_exists_fun A).mp (hs j)
  have eq : (Matrix.of fun i j => D (v j) i) =
      (Matrix.of fun i j => D (c j) i) * (Matrix.of fun i j => b j i) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← hb j, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [eq, Matrix.det_mul] at hv
  exact left_ne_zero_of_mul hv

/-- It suffices to know that the differential is nonsingular in the toral directions. -/
theorem det_centralizer (borel : PrincipalBorelStatement.{u}) (hc : GoodCharacteristic k p.base)
    (c : Module.Basis κ k (principalCentralizer p))
    (v : κ → Additive (lieKernel G k)) (hv : ∀ i, v i ∈ principalGrade p 0) (b : κ → A)
    (P : κ → adjointInvariants G) (D : κ → Additive (lieKernel G A) →ₗ[A] A)
    (hD : ∀ i y, Lie.evaluation G (DualNumber A) (jet (extend A (principalMinus p) + combine v b) y)
      (P i).val = dual (Lie.evaluation G A (extend A (principalMinus p) + combine v b) (P i).val)
        (D i y))
    (hd : (Matrix.of fun i j => D i (extend A (v j))).det ≠ 0) :
    (Matrix.of fun i j => D i (extend A (c j).val)).det ≠ 0 := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  refine det_ne_of_span _ (LinearMap.pi D) (fun i => extend A (c i).val) (fun i => extend A (v i))
    (span_toral p borel hc c v hv b _ ?_) hd
  intro u
  funext i
  exact differential_orbit (P i) (principalMinus p) u v b (D i) (hD i)

end Matrix
end Langlands.Ngo.Kostant
