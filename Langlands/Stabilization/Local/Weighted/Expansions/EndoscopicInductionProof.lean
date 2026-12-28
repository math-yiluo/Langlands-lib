import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicInduction
import Langlands.Stabilization.Local.Weighted.Expansions.RowInductionProof
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLawsProof
import Langlands.Stabilization.Local.Weighted.IndividualDescentProof

/-! # Transferring stable induction of logarithmic coefficients

Proof of `EndoscopicInductionStatement`, the tensor form of the lemma and
variant of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.12 (p. 300), following the regrouping in the proof of
II.1.14(i) (pp. 234–238). -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

variable {A B : Tests.{u,v}} {p : Filter A.Index} {q : Filter B.Index}
  {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ}
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K I' K' : Type} [Fintype I] [Fintype K] [Fintype I'] [Fintype K']
  {L₀ : WeightedTransfer A W} {M₀ : WeightedTransfer B W}
  {P₀ : CoefficientTransfer p L₀ F K K'} {Q : CoefficientTransfer q M₀ F I I'}

namespace EndoscopicRow

variable (Y : EndoscopicRow.{u,v,w,x,y} Q N)

/-- Including the class space after pulling back along the split isogeny is
`push` after including the primed class space. -/
lemma push_pull (i : Y.U) (J : Submodule ℤ (I → ℤ)) (J' : Y.above i J)
    (v : rationalU F N (Y.S' i) Y.n J'.val ⊗[ℂ]
      (stableFibre Q.p' Q.s ⧸ stableAnn Q.p' Q.s (Y.r' i))) :
    includeGerm _ _ (TensorProduct.map (Y.pull i J J')
      (Q.quotient Y.r (Y.E i) (Y.r' i) (Y.square i)) v) = Y.push i (includeGerm _ _ v) := by
  induction v using TensorProduct.inductionOn with
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul g q =>
    simp only [includeGerm, push, TensorProduct.map_tmul]
    rfl

/-- In the full germ space the endoscopic coefficient is the weighted sum of
the transfers of the stable tensors over the classes above `J`. -/
lemma sum_source (J : Submodule ℤ (I → ℤ)) (δ : stableFibre Q.p' Q.s) :
    includeGerm _ _ (rhoEndoscopicJ Y J δ) = ∑ i,
      matrixEndoscopicFactor M₀.datum (Y.E i).datum • Y.push i (Y.source i J δ) := by
  simp only [rhoEndoscopicJ, source, term, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul, push_pull]

end EndoscopicRow

namespace EndoscopicDiagram

variable {D : LeviRootRestriction E I K} {Y : EndoscopicRow.{u,v,w,x,y} Q N}
  {X : D.levis → EndoscopicRow.{u,v,w,x,y} P₀ N} {H : Type h} [CommGroup H]
  (C : EndoscopicDiagram D Y X H)
  (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ)

/-- Transfer of the induced stable fibre is induction of the transferred
fibre: the transpose of the square of constant terms, which commutes modulo
tests annihilated by the stable fibre. -/
lemma transfer_induce (δ : stableFibre P₀.p' P₀.s) :
    Q.fibre (C.stable δ) = induceAt p q C.constant C.supported (P₀.fibre δ) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change (C.stable δ).val (M₀.transfer f) = δ.val (L₀.transfer (C.constant f))
  have hd : δ.val ∈ (vanishing L₀.target P₀.p' ⊔ stableKernel L₀.target P₀.s).dualAnnihilator := by
    rw [Submodule.dualAnnihilator_sup_eq]
    exact δ.property
  have h := (Submodule.mem_dualAnnihilator _).mp hd _ (C.square f)
  rw [map_sub, sub_eq_zero] at h
  rw [C.transpose, h]

/-- The primed induction map followed by `push` is `push` followed by the
unprimed transport. -/
lemma push_primed (l : D.levis) (i : Y.U) (j : (X l).U) (hj : C.project l i = some j)
    (v : Germ (atOne F K') ℂ ⊗[ℂ]
      (stableFibre P₀.p' P₀.s ⧸ stableAnn P₀.p' P₀.s ((X l).r' j))) :
    Y.push i (C.primed R l i j hj v) = C.transport R l ((X l).push j v) := by
  induction v using TensorProduct.inductionOn with
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul g a =>
    obtain ⟨δ, rfl⟩ := (stableAnn P₀.p' P₀.s ((X l).r' j)).mkQ_surjective a
    simp only [EndoscopicRow.push, primed, transport, TensorProduct.map_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change _ ⊗ₜ[ℂ] (orbitalAnn q Y.r).mkQ (Q.fibre (C.stable δ)) = _
    rw [C.transfer_induce]
    rfl

variable (J : Submodule ℤ (I → ℤ)) (δ : stableFibre P₀.p' P₀.s)

/-- The lower values entering the descent regrouping: zero at a nonelliptic
projection, and the transported pushed lower stable tensors otherwise. -/
private def lowerValue (l : D.levis) : Option (X l).U →
    Germ (atOne F I) ℂ ⊗[ℂ] (geometricAt B q ⧸ orbitalAnn q Y.r)
  | none => 0
  | some j => ∑ J' ∈ D.above l J, C.transport R l ((X l).push j ((X l).source j J' δ))

private lemma push_projected (l : D.levis) (i : Y.U) (j : Option (X l).U)
    (hj : C.project l i = j) :
    C.e i l • Y.push i (C.projected R J δ l i j hj) =
      if C.leviElliptic l j then C.e i l • C.lowerValue R J δ l j else 0 := by
  cases j with
  | none => simp [projected, C.absent l]
  | some j =>
    rw [ite_eq_left (C.present l j).1, lowerValue, projected, map_sum]
    simp only [C.push_primed]

private lemma lower_sum (l : D.levis) :
    C.lower C.r l (C.lowerValue R J δ l) = ∑ J' ∈ D.above l J,
      C.transport R l (includeGerm _ _ (rhoEndoscopicJ (X l) J' δ)) := by
  rw [LeviProjection.lower, Fintype.sum_option, lowerValue, smul_zero, zero_add]
  simp only [EndoscopicRow.sum_source, map_sum, map_smul, lowerValue, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matrixEndoscopicFactor, C.indices.2, (C.present l j).2]
  simp only [endoscopicFactor, (C.present l j).1, (X l).elliptic j, ite_true]

/-- II.3.12 for the transferred terms of one diagram, from the individual
primed stable induction identities. -/
lemma regroup (hs : ∀ i, Y.source i J (C.stable δ) = ∑ l : D.levis,
    C.e i l • C.projected R J δ l i (C.project l i) rfl) :
    includeGerm _ _ (rhoEndoscopicJ Y J (C.stable δ)) =
      ∑ l : D.levis, (descentD D.aG D.aR D.aM l : ℂ) • ∑ J' ∈ D.above l J,
        C.transport R l (includeGerm _ _ (rhoEndoscopicJ (X l) J' δ)) := by
  have ht (i : Y.U) : Y.push i (Y.source i J (C.stable δ)) = C.terms (C.lowerValue R J δ) i := by
    rw [hs i, map_sum, DescentDiagram.terms]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
    exact C.push_projected R J δ l i _ rfl
  have hw (i : Y.U) : matrixEndoscopicFactor M₀.datum (Y.E i).datum =
      endoscopicFactor (C.ambientElliptic i) C.m (C.ambientIndex i) := by
    simp only [matrixEndoscopicFactor, C.indices.1, (C.top i).2, endoscopicFactor,
      (C.top i).1, Y.elliptic i, ite_true]
  rw [Y.sum_source]
  simp only [ht, hw]
  rw [C.sum_terms]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [C.spaces.1, C.spaces.2.1, C.spaces.2.2.1, C.spaces.2.2.2 l, C.lower_sum]

end EndoscopicDiagram

/-- The first conjunct of `EndoscopicInductionStatement`: II.3.12 for the
transferred terms. -/
theorem transferredInduction : TransferredInductionStatement.{u,v,w,x,y,a,h} := by
  intro A B p q W _ _ F _ _ _ _ _ N _ E _ _ _ I K I' K' _ _ _ _ D L M P Q Y X H _ C R _ J δ
  exact C.regroup R J δ

/-- MW II.3.12, lemma and variant: induction of the endoscopic coefficients,
with the quasi-split inner identity convention as a separate case. -/
theorem endoscopicInduction : EndoscopicInductionStatement.{u,v,w,x,y,z,a,b,h} := by
  refine ⟨transferredInduction, ?_⟩
  intro A B p q s t W _ _ F _ _ _ _ _ N hN E _ _ _ I K _ _ D Y X O R hR J δ δ' he
  simp only [rhoIdentityJ_eq, StableRow.rho, LinearMap.comp_apply, he]
  exact (rowInduction A B p q s t W F N hN E I K D Y X O).2 R hR J (forgetStable p s δ)

end Langlands.Stabilization.Local.Weighted.Expansions
