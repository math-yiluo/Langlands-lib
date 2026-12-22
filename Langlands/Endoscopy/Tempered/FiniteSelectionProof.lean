import Langlands.Endoscopy.Tempered.FiniteSelectionStatement
import Langlands.Endoscopy.Tempered.LeviOrbitCountProof
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof

/-! # Counts in the two geometries of finite local selection -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction Whittaker
open ConnectedLevi LeviSections MeasureTheory TablePlace FiniteLocal

universe u v w i g r o a j l t k b

namespace FiniteLocal

private theorem regroup {F : Type o} [Fintype F] {I : F → Type} [∀ b, Fintype (I b)]
    {J : Type j} [Fintype J] [DecidableEq J] {Z : Type k} (pick : J → Z)
    (tag : ∀ b, I b → Option J) (count : J → ℕ)
    (hc : ∀ d, count d = ∑ b, ∑ a, if tag b a = some d then 1 else 0) (z : Z) :
    (∑ d, if pick d = z then count d else 0) =
      ∑ b, ∑ a, if (tag b a).map pick = some z then 1 else 0 := by
  have aux (d : J) : (if pick d = z then count d else 0) =
      ∑ b, ∑ a, if tag b a = some d then (if pick d = z then (1 : ℕ) else 0) else 0 := by
    by_cases he : pick d = z <;> simp [he, hc d]
  simp_rw [aux]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases tag b a with
  | none => simp
  | some d => simp

private theorem section_surj {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M) (H : OpenSubgroup G)
    {X : Type r} [AddCommGroup X] [Module ℂ X] {σ τ : Representation ℂ (Q A H) X}
    (T : (smoothInduced (Q A H) σ).IntertwiningMap (smoothInduced (Q A H) τ))
    (B : τ.Equiv σ) (hi : InverseLaw T) : Function.Surjective (paired A H T B) := by
  obtain ⟨R, _, hR⟩ := hi
  let e := smoothInducedEquiv (Q A H) B
  intro y
  refine ⟨R (e.symm y), ?_⟩
  change e (T (R (e.symm y))) = y
  rw [hR, e.apply_symm_apply]

section Induction
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] {A : ParabolicModel G M} {H : OpenSubgroup G}
    {w : A.Lift} {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}

/-- A normalized operator with an inverse law has a surjective self map:
it is the normalized operator followed by an equivalence on sections. -/
private theorem onto_self (O : ParabolicModel.Operator π w) (hi : InverseLaw O.normalized) :
    Function.Surjective O.selfMap := by
  obtain ⟨S, -, hS⟩ := hi
  let e : Representation.Equiv ((π.comp w.act.symm.toMonoidHom).comp A.project)
      (π.comp A.project) := Representation.Equiv.mk O.extension.toLinearEquiv
        (fun p => O.extension.isIntertwining' (A.project p))
  let E := smoothInducedEquiv A.P (twistEquiv A.half.toMonoidHom e)
  intro f
  refine ⟨S (E.symm f), ?_⟩
  change E (O.normalized (S (E.symm f))) = f
  rw [hS, E.apply_symm_apply]
end Induction

variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H]
    (hc : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K)
    {Z : Type k} {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
    (Y : ∀ d, Representation ℂ P.H (W d)) (T : ∀ d, (Y d).IntertwiningMap (Y d))

omit [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H] in
set_option maxHeartbeats 3500000 in
private theorem orbit_total (C : Cover.{u,v,w,i,g,r,o,a,j,l,t} P) (S : C.E.Series)
    (pick : FixedClass C.E.C C.E.W → Z)
    (h : let _ : MeasurableSpace C.E.L.toSubgroup := borel _
         ∃ ν : Measure C.E.L.toSubgroup, ν.IsHaarMeasure ∧ ∀ z : Z, ∃ d : C.E.J,
           OrbitFibre C.E.L.toSubgroup ν P.inducingAt C.E.C S.label
             {d' | (C.E.tag d').map pick = some z} d P.sourceIndex) (z : Z) :
    let _ := S.fin
    (∑ b, ∑ k, if (C.E.tag (S.label b k)).map pick = some z then 1 else 0) = P.sourceIndex := by
  let _ := S.fin
  let _ : MeasurableSpace C.E.L.toSubgroup := borel _
  let _ : BorelSpace C.E.L.toSubgroup := ⟨rfl⟩
  let _ : LocallyCompactSpace C.E.L.toSubgroup := C.E.L.isOpen.locallyCompactSpace
  obtain ⟨ν, hν, hA⟩ := h
  obtain ⟨d, hd⟩ := hA z
  have ha (b : P.residualOcc) : IsAdmissible (res C.E.L P.inducingAt b) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup
      (Langlands.SmoothRep.of (P.inducingAt b) (C.E.packet.admissible b).1)
      (C.E.packet.admissible b) C.E.L
  have hh := leviOrbitCount C.E.L.toSubgroup ν P.inducingAt ha C.E.C C.E.packet.distinct
    S.label (fun b => ⟨S.pieces b⟩) S.onto _ d P.sourceIndex hd
  refine Eq.trans ?_ hh
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
  split <;> split <;> first | rfl | contradiction

include hc in
set_option maxHeartbeats 8000000 in
private theorem by_cover (C : Cover.{u,v,w,i,g,r,o,a,j,l,t} P) (S : C.E.Series)
    (pick : FixedClass C.E.C C.E.W → Z)
    (hpair : ∀ d, PairedEquiv P.c (C.E.Y d.val)
      (paired (model P) (identity P) (C.T d.val) (C.E.pairing S d)) (Y (pick d)) (T (pick d)))
    (htotal : let _ := S.fin
      ∀ z, (∑ b, ∑ k, if (C.E.tag (S.label b k)).map pick = some z then 1 else 0) =
      P.sourceIndex) : P.SourceSelection.{u,v,w,i,g,r,o,a,j,max g r,0,l,t,k,b} Y T P.sourceIndex := by
  obtain ⟨d, hg, hu⟩ := C.generic.generic
  let d₀ : FixedClass C.E.C C.E.W := ⟨d, C.fixed d hg⟩
  obtain ⟨D, counts, occurs⟩ := leviResolution (model P) (identity P) C.E.cover P.inducingAt
    (lift P) P.pairedAt (fun b => P.R.adm P.p ((P.B.packet P.p.residual).toSupport b))
    (fun e : FixedClass C.E.C C.E.W => C.E.σ e.val) (fun e => C.E.τ e.val)
    (fun e => C.T e.val) (C.E.pairing S) (C.decomposition S hc)
  have hocc : ∃ b k, (C.decomposition S hc).tag b k = some d₀ := by
    obtain ⟨b,k,hk⟩ := S.onto d₀.val
    refine ⟨b, k, ?_⟩
    change C.E.tag (S.label b k) = some d₀
    rw [hk]
    unfold Chart.tag
    split
    · rfl
    next hn => exact (hn d₀.property).elim
  apply Or.inl
  refine ⟨{
    ε := C.ε
    conj := C.conj
    preserves := C.preserves
    J := FixedClass C.E.C C.E.W
    V := fun e => SmoothFunctions (intersection P) (C.E.σ e.val)
    Y := fun e => C.E.Y e.val
    adm := C.adm
    T := fun e => paired (model P) (identity P) (C.T e.val) (C.E.pairing S e)
    S := D
    U := C.generic.U
    χ := C.generic.χ
    split := C.split
    d₀ := d₀
    line := ?_
    unique := ?_
    occurs := (occurs d₀).mpr hocc
    surj := section_surj (model P) (identity P) (C.T d) (C.E.pairing S d₀) (C.inverse d) },
    pick, hpair, ?_⟩
  · exact (C.generic.heredity d).some.finrank_eq.symm.trans (C.generic.one d hg)
  · intro e he hgen
    exact he (Subtype.ext (hu e.val ((C.generic.heredity e.val).some.toEquiv.nontrivial_congr.mpr hgen)))
  · intro z
    exact (regroup pick (C.decomposition S hc).tag D.count counts z).trans (htotal z)

include hc in
set_option maxHeartbeats 2800000 in
private theorem by_inside (I : Inside.{u,v,w,i,g,r,o,a,l,t} P) (pick : P.residualOcc ≃ Z)
    (hpair : ∀ b, PairedEquiv P.c (P.piece b) (I.connectedOperator b) (Y (pick b)) (T (pick b))) :
    P.SourceSelection.{u,v,w,i,g,r,o,a,j,max g r,0,l,t,k,b} Y T P.sourceIndex := by
  obtain ⟨b₀, h₀, huniq⟩ := I.generic.generic
  apply Or.inr
  refine ⟨{ even := I.even, inside := I.inside, lift := I.D.lift,
            ε := I.ε, outside := I.outside, square := I.square, cover := I.cover,
            conj := I.conj, preserves := I.preserves,
            T := I.connectedOperator, sections := I.onSections hc,
            adm := I.adm, split := I.split, U := I.generic.U, χ := I.generic.χ,
            d := I.d, stable := I.stable, fixes := I.fixes,
            b₀ := b₀, line := ?_, unique := ?_,
            surj := onto_self (P.pairedAt b₀) (I.inverse b₀) }, pick, hpair, ?_⟩
  · obtain ⟨e⟩ := I.generic.heredity b₀
    exact e.finrank_eq.symm.trans (I.generic.one b₀ h₀)
  · intro b hb h
    obtain ⟨e⟩ := I.generic.heredity b
    exact hb (huniq b (e.toEquiv.nontrivial_congr.mpr h))
  · intro z
    simp [show ∀ b, pick b = z ↔ b = pick.symm z from fun _ => pick.eq_symm_apply.symm]

end FiniteLocal

set_option maxHeartbeats 2800000 in
theorem finiteSelection : FiniteSelectionStatement.{u,v,w,i,g,r,o,a,j,l,t,k,b} := by
  intro P _ _ hc Z W _ _ Y T hs
  have hi : P.sourceIndex ≠ 0 := by
    unfold sourceIndex
    cases P.B.C.kind (P.B.P P.x).group <;> norm_num [ECR.Kind.index]
  refine ⟨hi, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hi), ?_⟩
  rcases hs with ⟨C, S, pick, hpair, ho⟩ | ⟨I, pick, hpair⟩
  · exact by_cover hc Y T C S pick hpair (orbit_total C S pick ho)
  · exact by_inside hc Y T I pick hpair

end Langlands.Endoscopy.Tempered
