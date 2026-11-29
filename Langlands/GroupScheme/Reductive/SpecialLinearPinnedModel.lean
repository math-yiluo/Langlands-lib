import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.LinearAlgebra.CorootSpanCartanEquivProof

/-! # A coordinate special linear model of a simply connected split pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open SpecialLinear.FinSucc

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- A simply connected split `Aₙ` pinning admits an isomorphism from `SL_{n+1}`
identifying the diagonal torus and its coordinate roots and coroots, including
the numbered simple roots and coroots. -/
theorem SplitPinning.exists_specialLinearPinnedModel (p : SplitPinning G)
    (hsc : IsSimplyConnected G) (n : ℕ) (e : p.base.support ≃ Fin n)
    (hA : ∀ i j : p.base.support, p.rootDatum.pairing i.val j.val = CartanMatrix.A n (e i) (e j)) :
    ∃ (F : SpecialLinear.groupScheme (Fin (n + 1)) (CommRingCat.of k) ≅ G)
      (τ : splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift (Fin n)) ≅ p.torus),
      diagonalTorus n (CommRingCat.of k) ≫ F.hom =
        CommGroupScheme.groupHom τ.hom ≫ p.inclusion ∧
      (∀ a : p.base.support,
        characterLattice.congr τ (rootChar n k (e a).castSucc (e a).succ) = p.rootDatum.root a ∧
        cocharacterLattice.congr τ (corootChar n k (e a).castSucc (e a).succ) =
          p.rootDatum.coroot a) ∧
      (∀ i j : Fin (n + 1), i ≠ j → ∃ r : p.rootIndex,
        characterLattice.congr τ (rootChar n k i j) = p.rootDatum.root r ∧
        cocharacterLattice.congr τ (corootChar n k i j) = p.rootDatum.coroot r) := by
  classical
  obtain ⟨J, hJ, Q, hQ, hred, B, eQ, hspan, hsimple, hcartan⟩ := exists_coordinateRootDatum n k
  let : Finite J := hJ
  let : Q.IsReduced := hred
  let : p.rootDatum.IsReduced := p.isReduced
  let S := SpecialLinear.groupScheme (Fin (n + 1)) (CommRingCat.of k)
  let : IsAffineHom S.X.hom := SpecialLinear.isAffineHom_groupScheme _ _
  let hS := SpecialLinear.isConnectedReductive k (Fin (n + 1)) 0
  let s : SplitPinning S :=
    { isConnectedReductive := hS
      torus := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift (Fin n))
      inclusion := diagonalTorus n (CommRingCat.of k)
      isSplitTorus := isSplitTorus_diagonalTorus n k
      isMaximalTorus := isMaximalTorus_diagonalTorus n k
      rootIndex := J
      rootDatum := Q
      isRootDatum := hQ
      isReduced := hred
      base := B
      pinning := RootPinning.ofSplitMaximalTorus hS (isSplitTorus_diagonalTorus n k) _
        (isMaximalTorus_diagonalTorus n k) Q hQ B }
  let eB : B.support ≃ p.base.support := eQ.trans e.symm
  have hpair (a b : B.support) : p.rootDatum.pairing (eB a) (eB b) = Q.pairing a b := by
    rw [hcartan, hA]
    simp [eB]
  have hpSpan : p.rootDatum.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  obtain ⟨f, hf⟩ := Langlands.LinearAlgebra.corootSpanCartanEquiv _ _ _ _ _ _ Q p.rootDatum
    B p.base hspan hpSpan eB hpair
  have hbase (a : J) : a ∈ B.support ↔ f.indexEquiv a ∈ p.base.support := by
    constructor
    · intro ha
      have he := hf ⟨a, ha⟩
      rw [he]
      exact (eB ⟨a, ha⟩).property
    · intro ha
      have he := hf (eB.symm ⟨_, ha⟩)
      rw [Equiv.apply_symm_apply] at he
      exact f.indexEquiv.injective he ▸ (eB.symm ⟨f.indexEquiv a, ha⟩).property
  obtain ⟨E, hE, _⟩ := pinnedIsomorphism k S G s p f hbase
  refine ⟨E.groupIso, E.torusIso, E.square, ?_, ?_⟩
  · intro a
    let b : B.support := eQ.symm (e a)
    have hb : eQ b = e a := eQ.apply_symm_apply _
    have ha : eB b = a := by simp [eB, hb]
    have hr := E.root_eq (b : J)
    have hc := E.coroot_eq (b : J)
    change characterLattice.congr E.torusIso (Q.root b) = p.rootDatum.root (E.indexEquiv b) at hr
    change cocharacterLattice.congr E.torusIso (Q.coroot b) =
      p.rootDatum.coroot (E.indexEquiv b) at hc
    rw [coroot_eq_corootChar hQ (hsimple b), hb, hE.2.2, hf b, ha] at hc
    rw [hsimple b, hb, hE.2.2, hf b, ha] at hr
    exact ⟨hr, hc⟩
  · intro i j hij
    obtain ⟨a, ha⟩ := hQ.2.1.symm ▸ rootChar_mem_roots (k := k) hij
    have hr := E.root_eq a
    have hc := E.coroot_eq a
    change characterLattice.congr E.torusIso (Q.root a) = p.rootDatum.root (E.indexEquiv a) at hr
    change cocharacterLattice.congr E.torusIso (Q.coroot a) =
      p.rootDatum.coroot (E.indexEquiv a) at hc
    rw [ha] at hr
    rw [coroot_eq_corootChar hQ ha] at hc
    exact ⟨_, hr, hc⟩

/-- Actual matrix coordinates for a simply connected split type `A` group,
with the root and coroot identifications. -/
def SpecialLinearPinnedModelStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsSimplyConnected G → ∀ (p : SplitPinning G)
    (n : ℕ) (e : p.base.support ≃ Fin n),
    (∀ i j : p.base.support, p.rootDatum.pairing i.val j.val = CartanMatrix.A n (e i) (e j)) →
    ∃ (F : SpecialLinear.groupScheme (Fin (n + 1)) (CommRingCat.of k) ≅ G)
      (τ : splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift (Fin n)) ≅ p.torus),
      diagonalTorus n (CommRingCat.of k) ≫ F.hom =
        CommGroupScheme.groupHom τ.hom ≫ p.inclusion ∧
      (∀ a : p.base.support,
        characterLattice.congr τ (rootChar n k (e a).castSucc (e a).succ) = p.rootDatum.root a ∧
        cocharacterLattice.congr τ (corootChar n k (e a).castSucc (e a).succ) =
          p.rootDatum.coroot a) ∧
      (∀ i j : Fin (n + 1), i ≠ j → ∃ r : p.rootIndex,
        characterLattice.congr τ (rootChar n k i j) = p.rootDatum.root r ∧
        cocharacterLattice.congr τ (corootChar n k i j) = p.rootDatum.coroot r)

theorem specialLinearPinnedModel : SpecialLinearPinnedModelStatement.{u} := by
  intro k _ G _ hsc p n e hA
  exact p.exists_specialLinearPinnedModel hsc n e hA

end Langlands.GroupScheme
