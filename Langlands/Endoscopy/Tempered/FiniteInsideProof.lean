import Langlands.Endoscopy.Tempered.FiniteLocalTools

/-! # The two-coset case of finite local detection -/

noncomputable section
namespace Langlands.Endoscopy.Tempered.FiniteLocal
open Langlands.Endoscopy.Classification Induction Whittaker LeviSections

universe u v w i g r o a l t

section Induction
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] {A : ParabolicModel G M} {H : OpenSubgroup G}
    {w : A.Lift} {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}

/-- The paired map is the composite with an equivalence on sections. -/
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

omit [IsTopologicalGroup G] in
private theorem inside_iff (D : Line A H w) (n : radical A) (x : G) :
    w.rep⁻¹ * (n : G) * x ∈ H ↔ x ∈ H :=
  H.toSubgroup.mul_mem_cancel_left (H.mul_mem (H.inv_mem D.lift) (D.inside n.property))

/-- The integration points over `x` lie in `H` exactly when `x` does. Compare
with the connected formula on `H` and with the zero formula outside. -/
private theorem unpaired [IsTopologicalGroup M] (D : Line A H w)
    (hc : ∀ K : OpenSubgroup M, ∃ L : OpenSubgroup M, IsCompact (L : Set M) ∧ L ≤ K)
    (hs : IsSmooth π) (O : ParabolicModel.Operator π w) (ha : Ambient D O π)
    {τ : Representation ℂ (Q A H) V}
    (T : (smoothInduced (Q A H) (restricted A H π)).IntertwiningMap (smoothInduced (Q A H) τ))
    (ht : Connected D T π) (j : SectionIntertwiner A.P H (inducing A π))
    (hj : ExtendsInductionByZero A.P H (inducing A π) j)
    (f : SmoothFunctions (Q A H) (restricted A H π)) :
    (∀ h : H, eval _ _ (O.normalized (j f)) h = eval _ _ (T f) h) ∧
    ∀ x, x ∉ H → eval _ _ (O.normalized (j f)) x = 0 := by
  constructor
  · intro h
    apply separate hc hs
    intro ℓ
    refine Formula.compare (ha (j f) h ℓ) (ht f h ℓ) ?_
    intro n
    let y : H := ⟨_, (inside_iff D n h).mpr h.property⟩
    exact (congrArg ℓ.val (hj.1 f y)).trans
      (onH_apply H (fun k => ℓ.val (eval _ _ f k)) y).symm
  · intro x hx
    apply separate hc hs
    intro ℓ
    rw [map_zero]
    refine Formula.compare (ha (j f) x ℓ) (formula_zero D x) ?_
    intro n
    exact (congrArg ℓ.val (hj.2 f _ (mt (inside_iff D n x).mp hx))).trans (map_zero _)

end Induction

namespace Inside
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} (I : Inside.{u,v,w,i,g,r,o,a,l,t} P)

/-- Restrict the paired extension to the connected parabolic and retain the half modulus. -/
private def extension (P : TablePlace.{u,v,w,i,g,r,o,a}) (b : P.residualOcc) :
    (translatedFiber P b).Equiv
      (openSubgroupInducingRepresentation P.parabolic (identity P) (P.twistAt b)) :=
  let e : Representation.Equiv
      (((P.inducingAt b).comp (lift P).act.symm.toMonoidHom).comp (project P))
      ((P.inducingAt b).comp (project P)) :=
    Representation.Equiv.mk (P.pairedAt b).extension.toLinearEquiv
      (fun p => (P.pairedAt b).extension.isIntertwining' (project P p))
  twistEquiv (half P).toMonoidHom e

/-- The connected operator with the given Levi pairing. -/
def connectedOperator (b : P.residualOcc) : (P.piece b).IntertwiningMap (P.piece b) :=
  paired (model P) (identity P) (I.T b) (extension P b)

set_option maxHeartbeats 1200000 in
/-- The actual normalized operator satisfies both parts of the section comparison. -/
theorem onSections
    (hc : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K) (b : P.residualOcc) :
    P.OnSections b (I.connectedOperator b) := by
  intro j hj f
  obtain ⟨hon, hoff⟩ := unpaired I.D hc (I.smooth b) (P.pairedAt b) (I.full b)
    (I.T b) (I.integral b) j hj f
  exact ⟨fun h => congrArg (P.pairedAt b).extension (hon h), hoff⟩

end Inside

set_option maxHeartbeats 1200000 in
/-- The unique generic inducing occurrence supplies the distinguished connected piece. -/
theorem insideResult (P : TablePlace.{u,v,w,i,g,r,o,a})
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H]
    (hc : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K)
    (I : Inside.{u,v,w,i,g,r,o,a,l,t} P) : Nonempty P.TwoCoset.{u,v,w,i,g,r,o,a,l,t} := by
  obtain ⟨b₀, h₀, huniq⟩ := I.generic.generic
  refine ⟨{ even := I.even, inside := I.inside, lift := I.D.lift,
            ε := I.ε, outside := I.outside, square := I.square, cover := I.cover,
            conj := I.conj, preserves := I.preserves,
            T := I.connectedOperator, sections := I.onSections hc,
            adm := I.adm, split := I.split, U := I.generic.U, χ := I.generic.χ,
            d := I.d, stable := I.stable, fixes := I.fixes,
            b₀ := b₀, line := ?_, unique := ?_,
            surj := onto_self (P.pairedAt b₀) (I.inverse b₀) }⟩
  · obtain ⟨e⟩ := I.generic.heredity b₀
    exact e.finrank_eq.symm.trans (I.generic.one b₀ h₀)
  · intro b hb h
    obtain ⟨e⟩ := I.generic.heredity b
    exact hb (huniq b (e.toEquiv.nontrivial_congr.mpr h))

end Langlands.Endoscopy.Tempered.FiniteLocal
