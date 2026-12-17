import Langlands.Ngo.KostantJacobian
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Polynomiality of restriction to the principal affine slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme MvPolynomial
open scoped Langlands.GroupScheme.Lie.FieldLie
universe u
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {κ : Type} [Fintype κ] [DecidableEq κ] (p : SplitPinning G)

/-- Evaluation of adjoint invariants on the universal slice point. -/
def sliceMap (c : Module.Basis κ k (principalCentralizer p)) :
    adjointInvariants G →ₐ[k] MvPolynomial κ k :=
  (Lie.evaluation G (MvPolynomial κ k) (extend (MvPolynomial κ k) (principalMinus p) +
    combine (fun i => (c i).val) X)).comp (adjointInvariants G).val

omit [DecidableEq κ] in
private lemma sum_degree {d h : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hs : 2 * ∑ i, (d i - 1) = 2 * ∑ i, h i) :
    ∑ i, d i = ∑ i, (h i + 1) := by
  have he : ∑ i, (d i - 1) = ∑ i, h i := by omega
  rw [Finset.sum_add_distrib, ← he, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hd i)).symm

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1000000 in
private lemma sliceMap_of_generators (borel : PrincipalBorelStatement.{u})
    (hc : GoodCharacteristic k p.base) (c : Module.Basis κ k (principalCentralizer p))
    (v : κ → Additive (lieKernel G k)) (hv : ∀ i, v i ∈ principalGrade p 0)
    (ht : Function.Injective ((Lie.evaluation G (MvPolynomial κ k) (combine v X)).comp
      (adjointInvariants G).val))
    (e : MvPolynomial κ k ≃ₐ[k] adjointInvariants G) (d h : κ → ℕ)
    (hgrade : ∀ i, (c i).val ∈ principalGrade p (h i))
    (hh : ∀ i, IsHomogeneous
      (Lie.evaluation G (MvPolynomial κ k) (combine v X) (e (X i)).val) (d i))
    (hs : ∑ i, d i = ∑ i, (h i + 1))
    (hn : (Matrix.of fun i j => pderiv j
      (Lie.evaluation G (MvPolynomial κ k) (combine v X) (e (X i)).val)).det ≠ 0) :
    Function.Bijective (sliceMap p c) := by
  let P (i : κ) := e (X i)
  let u (i : κ) := (c i).val
  let q (i : κ) := mixed p u v (P i)
  let w (i : κ) := h i + 1
  let W : κ ⊕ κ → ℕ := Sum.elim w (fun _ => 1)
  let r : MvPolynomial (κ ⊕ κ) k →ₐ[k] MvPolynomial κ k := aeval (Sum.elim X (fun _ => 0))
  have hd (i : κ) (B : Type u) [CommRing B] [Algebra k B] (x : Additive (lieKernel G B)) (z : B) :
      Lie.evaluation G B (z • x) (P i).val = z ^ d i * Lie.evaluation G B x (P i).val :=
    invariant_scale v ht (P i) (hh i) x z
  have hq (i : κ) : IsWeightedHomogeneous W (q i) (d i) :=
    family_homogeneous p W (fun j => X (.inl j)) (fun j => X (.inr j))
      (fun j => isWeightedHomogeneous_X k W (.inl j))
      (fun j => isWeightedHomogeneous_X k W (.inr j)) hgrade hv (P i) (hd i)
  have hr (i : κ) : r (q i) = sliceMap p c (P i) := by
    unfold q r
    rw [mixed_eval]
    simp only [Sum.elim_inl, Sum.elim_inr, family, combine_zero, add_zero]
    rfl
  have hw (i : κ) : IsWeightedHomogeneous w (r (q i)) (d i) := by
    unfold q r
    rw [mixed_eval]
    exact family_homogeneous p w X (fun _ => 0)
      (fun j => isWeightedHomogeneous_X k w j) (fun _ => isWeightedHomogeneous_zero k w 1)
      hgrade hv (P i) (hd i)
  have hb := bijective_of_partial_det (w := w) (d := d) (fun i => Nat.succ_pos _) q hq hs _
    (mixed_det p borel hc c hv P hn) r (fun i => aeval_X _ _) (fun i => aeval_X _ _) hw
  have he : aeval (R := k) (fun i => r (q i)) = (sliceMap p c).comp e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    exact hr i
  rw [he] at hb
  exact (Function.Bijective.of_comp_iff (sliceMap p c) e.bijective).mp hb

private lemma lattices :
    (Module.Free ℤ (characterLattice p.torus) ∧ Module.Finite ℤ (characterLattice p.torus)) ∧
    (Module.Free ℤ (cocharacterLattice p.torus) ∧ Module.Finite ℤ (cocharacterLattice p.torus)) := by
  obtain ⟨J, _, ⟨e⟩⟩ := p.isSplitTorus
  let f : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) J :=
    CommGroupScheme.isoOfGroupIso e
  let x : characterLattice p.torus ≃ₗ[ℤ] (J → ℤ) :=
    ((characterLattice.congr f).trans (splitTorus.characterLatticeEquiv k J)).toIntLinearEquiv
  let y : cocharacterLattice p.torus ≃ₗ[ℤ] (J → ℤ) :=
    ((cocharacterLattice.congr f).trans (splitTorus.cocharacterLatticeEquiv k J)).toIntLinearEquiv
  exact ⟨⟨Module.Free.of_equiv x.symm, Module.Finite.equiv x.symm⟩,
    ⟨Module.Free.of_equiv y.symm, Module.Finite.equiv y.symm⟩⟩

set_option maxHeartbeats 1000000 in
/-- The restriction homomorphism gives polynomial coordinates on the principal slice. -/
theorem sliceMap_bijective (borel : PrincipalBorelStatement.{u})
    (poly : ToralPolynomialityStatement.{u,u,u,u}) (jac : ToralJacobianStatement.{u,u,u,u})
    (hc : GoodCharacteristic k p.base) (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum)
    (he : IsChevalleyRestriction p e) :
    ∃ c : Module.Basis (Fin (Module.finrank ℤ (characterLattice p.torus))) k
      (principalCentralizer p), Function.Bijective (sliceMap p c) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := lattices p
  have := p.isReduced
  obtain ⟨F⟩ := poly k _ _ _ p.rootDatum p.base hc
  let L := Module.finBasis ℤ (characterLattice p.torus)
  obtain ⟨hn, hd⟩ := degree_count jac p.base hc F L
  obtain ⟨c, h, hgrade, hh⟩ := centralizer_basis p borel hc
  obtain ⟨r, hr, hf⟩ := he
  obtain ⟨v, hv, htor⟩ := toral_directions p L hr
  let I := Fin (Module.finrank ℤ (characterLattice p.torus))
  let E := Lie.evaluation G (MvPolynomial I k) (combine v X)
  have heval (f : adjointInvariants G) : E f.val = toralCoordinates k L (e f).val := by
    rw [hf, ← aeval_X_left_apply (toralCoordinates k L (r f.val))]
    exact htor _ X f.val
  have hi : Function.Injective (E.comp (adjointInvariants G).val) := by
    intro f g eq
    apply e.injective
    apply Subtype.ext
    apply (toralCoordinates k L).injective
    rw [← heval, ← heval]
    exact eq
  let g := F.equiv.trans e.symm
  have hg (i : I) : E (g (X i)).val = F.polynomial L i := by
    rw [heval]
    simp [g, ToralGenerators.polynomial]
  refine ⟨c, sliceMap_of_generators p borel hc c v hv hi g F.degree h hgrade ?_
    (sum_degree F.positive (hd.trans hh.symm)) ?_⟩
  · intro i
    change IsHomogeneous (E (g (X i)).val) _
    rw [hg]
    exact F.homogeneous L i
  · change (Matrix.of fun i j => pderiv j (E (g (X i)).val)).det ≠ 0
    simp_rw [hg]
    exact hn

end Langlands.Ngo.Kostant
