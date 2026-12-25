import Langlands.Endoscopy.CoTempered.InitialMoves
import Langlands.Representation.Classification.AdjacentUnlinkedSegmentSwapProof
import Langlands.Representation.Classification.SegmentLinkageOrientationProof
import Langlands.Representation.Filtration.MultiplicityTransportProof

/-! # Swapping a singleton and detecting its residual embedding -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification ECR InitialLanglands
open Langlands.Classification.SegmentCenter Aubert.General SmoothRep MixedProductTensor
open scoped Classical

universe g r i o w t v k l u
namespace InitialMoves

private theorem separate {p : ℕ} [Fact p.Prime] {F : PadicField.{g} p}
    {D : F.TopologicalData} {Δ Γ : D.Segment.{max g r,g}} {y d : ℕ}
    (hΔ : HasCenter Δ (-(y : ℝ)/2)) (hΓ : HasCenter Γ ((1-(d : ℝ))/2))
    (hy : Δ.length = y+1) (h1 : Γ.length = 1) (hd : 2 ≤ d) (hle : d-1 ≤ y) :
    ¬ Δ.IsLinked Γ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : (d : ℝ) ≤ y + 1 := by exact_mod_cast (show d ≤ y+1 by omega)
  intro h
  rcases h.precedes_or_precedes with h | h
  · obtain ⟨j,_,hb⟩ := h.2
    unfold HasCenter at hΔ hΓ
    rw [hb, PadicField.TopologicalData.CuspidalDatum.twist_twist] at hΓ
    have he := Δ.base.strictAnti_scalarUniformizerNorm_twist.injective (hΔ.trans hΓ.symm)
    rw [hy,h1] at he
    push_cast at he
    have hj : (j : ℝ) ≤ y := by linarith
    have hj' : j ≤ y := by exact_mod_cast hj
    exact h.1.2.1 (PadicField.TopologicalData.Segment.support_subset_of_base_shift hb (by omega))
  · exact hΓ.not_precedes_of_lt hΔ (by linarith) h

variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
  {G H : LocalGroup.{g}} {m : HalfMultisegment Λ}
  {E : Type u} [Field E] [TopologicalSpace E]

private theorem interchange {L : S.Induced G H (S.opposite m)} {τ : H.Irr.{g,max g r}}
    {y d : ℕ} {xs : List (W × ℤ × ℕ)} (P : Pair f L τ y d xs) (hd : 2 ≤ d) (hle : d-1 ≤ y) :
    Nonempty (Representation.Equiv (L.ind τ) (P.R.ind τ)) := by
  let := P.prime
  let := P.D.topology
  obtain ⟨e⟩ := Langlands.Classification.adjacentUnlinkedSegmentSwap.{g,r}
    P.F P.D P.n P.C P.heads P.j P.bound (separate P.left P.right P.long P.short hd hle)
  exact ⟨(P.before.trans (equivOfIso (P.outer.mapIso e))).trans P.after⟩

private theorem positive {M : Type*} [Group M] [TopologicalSpace M]
    {X Y : SmoothRep.{0,_,r} ℂ M} {n : ℕ} (hy : Y.IsIrreducible)
    (h : IsSubquotient Y X) (hm : HasJordanHolderMultiplicity X.obj Y.obj n) :
    0 < n := by
  have hf : X.HasFiniteLength := by
    obtain ⟨_,s,hs,_⟩ := hm
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨s,hs⟩
  rw [← HasJordanHolderMultiplicity.unique
    (IrreducibleGrothendieckProof.compositionMultiplicity_witness ⟨X,hf⟩ Y) hm]
  exact (compositionMultiplicity_pos_iff_isSubquotient _ Y hy).mpr h

private theorem transport {M : Type*} [Group M] [TopologicalSpace M]
    {J : SmoothRep.{0,_,r} ℂ M}
    {L : Type*} {Z : Type*} [Group L] [TopologicalSpace L] [Group Z] [TopologicalSpace Z]
    (e : M ≃ₜ* L × Z) (A : SmoothRep.{0,_,r} ℂ L)
    {X Y : SmoothRep.{0,_,r} ℂ Z} (c : X ≅ Y) {n : ℕ}
    (hm : HasJordanHolderMultiplicity J.obj
      (Rep.of ((externalObj (A,X)).representation.comp e.toMonoidHom)) n) :
    HasJordanHolderMultiplicity (pullback e.symm J).obj (externalObj (A,Y)).obj n := by
  have ht := (groupEquivJordanHolderMultiplicityTransport ℂ _ _ e.symm.toMulEquiv J.obj
    (Rep.of ((externalObj (A,X)).representation.comp e.toMonoidHom)) n).mp hm
  let j := externalMap (Representation.IntertwiningMap.id A.representation)
    (equivOfIso c).toIntertwiningMap
  have hj : Function.Bijective j :=
    TensorProduct.map_bijective (LinearEquiv.refl ℂ A).bijective (equivOfIso c).toLinearEquiv.bijective
  let E := (MultiplicityTransportProof.doublePullEquiv e.toMulEquiv
    (externalObj (A,X)).representation).trans (j.ofBijective hj)
  exact (equivJordanHolderMultiplicityTransport ℂ _ (pullback e.symm J).obj
    (pullback e.symm J).obj _ (externalObj (A,Y)).obj (Representation.Equiv.refl _) E n).mp ht

private theorem detect (D : TableJacquetData B E W) (a z : B.C.G) (b : W) (d : ℕ)
    (P : TableLevi B E a z (D.rank b)) (hp : D.levi a (D.rank b) z = some P)
    (π : (B.Y.group a).Irr.{g,max g r})
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (hB : TableAdmissible B) (hn : D.Actual N)
    (Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group z).X) (hf : Y.HasFiniteLength)
    (hi : (D.seg b d).IsIrreducible) (ha : (D.seg b d).IsAdmissible) :
    letI := LocalGroup.isNonarchimedean (B.Y.group a)
    IsUnimodularModulus P.U P.closed →
    InducedMap P.decomp P.closed P.equiv ((B.Y.group a).model π) (D.seg b d) Y →
    ∃ x : (B.Y.group z).Irr.{g,max g r},
      0 < N b d (Finsupp.single ⟨a,π⟩ 1) ⟨z,x⟩ ∧ IsSubrepresentation ((B.Y.group z).model x) Y := by
  let := LocalGroup.isNonarchimedean (B.Y.group a)
  intro hδ h
  obtain ⟨C,hC⟩ := h.residual hδ hi ha hf
  let w := irreducibleIsoClass C hC.simple
  let x : (B.Y.group z).Irr.{g,max g r} :=
    ⟨w,hB z w.exists_eq.choose w.exists_eq.choose_spec.choose⟩
  obtain ⟨e⟩ : Nonempty ((B.Y.group z).model x ≅ C) :=
    (irreducibleIsoClass_eq_iff w.exists_eq.choose_spec.choose hC.simple).mp
      w.exists_eq.choose_spec.choose_spec
  refine ⟨x,?_,?_⟩
  · have hm := hn b d ⟨a,π⟩ ⟨z,x⟩
    unfold TableJacquetData.Count at hm
    simp only [hp] at hm
    let J := (jacquetFunctor P.decomp P.closed).obj ((B.Y.group a).model π)
    exact positive hC.product hC.occurs (transport (J := J) P.equiv (D.seg b d) e hm)
  · obtain ⟨j,hj⟩ := hC.embedding
    exact ⟨ofHom ((hom j).comp (equivOfIso e).toIntertwiningMap),hj.comp (equivOfIso e).injective⟩

end InitialMoves

theorem initialMoves : InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} := by
  intro W _ V _ _ K B Λ S f E _ _ D T A N hB hn I runs
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro q H τ l r b c y d hd hle ⟨m,L,hl,j,hj⟩
    obtain ⟨P⟩ := I.pair q.1 H τ m L l r b c y d hd hl
    obtain ⟨e⟩ := InitialMoves.interchange P hd hle
    exact ⟨m,P.R,P.order,e.toIntertwiningMap.comp j,e.injective.comp hj⟩
  · rintro q H τ l b d hd ⟨m,L,hl,j,hj⟩
    let := LocalGroup.isNonarchimedean (B.Y.group q.1)
    obtain ⟨P⟩ := I.leading q.1 H τ m L l b d hd hl
    have map : InducedMap P.P.decomp P.P.closed P.P.equiv
        ((B.Y.group q.1).model q.2) (D.seg b d) P.Y :=
      InducedMap.of_embedding q.2.val.exists_eq.choose_spec.choose
        ⟨ofHom (P.stages.toIntertwiningMap.comp j),P.stages.injective.comp hj⟩
    obtain ⟨x,hx,k,hk⟩ := InitialMoves.detect D q.1 P.z b d P.P P.chosen q.2 N
      hB hn P.Y P.finite P.simple P.adm P.modulus map
    refine ⟨⟨P.z,x⟩,?_,P.n,P.R,P.order,P.remaining.toIntertwiningMap.comp (hom k),
      P.remaining.injective.comp hk⟩
    intro z
    by_cases hz : (⟨P.z,x⟩ : TableIrr B) = z
    · subst z
      rw [Finsupp.single_eq_same]
      exact hx
    · rw [Finsupp.single_eq_of_ne (Ne.symm hz)]
      exact Nat.zero_le _
  · intro b d hd p q
    obtain ⟨L,he,hN⟩ := runs b
    rw [← he,← hN d hd,← aubertAction_apply L.U.symm _ q,
      (L.commute d hd).symm, aubertAction_single]

end Langlands.Endoscopy.CoTempered
