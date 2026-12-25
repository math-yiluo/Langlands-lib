import Langlands.Stabilization.Local.Weighted.Expansions.RestrictionImage

/-! # Simultaneous lifting of normalized parabolic restrictions

Proof of `RestrictionImageStatement` (Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.3.1, p. 279), by descending induction on
the degree of the Levi filtration of I.4.2–3, pp. 76–81. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj PointInstances

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z w'

namespace CommonLevis

/-- If every restricted test `r f` is also some `r' g`, a distribution killing
all `r' g` kills all `r f`: the annihilator for `r'` lies in that for `r`. -/
private lemma orbitalAnn_mono {A : Tests.{u,v}} (L : Filter A.Index)
    {T : Type w} [AddCommGroup T] [Module ℂ T] {r : T →ₗ[ℂ] A.Q}
    {T' : Type w'} [AddCommGroup T'] [Module ℂ T'] {r' : T' →ₗ[ℂ] A.Q}
    (hr : LinearMap.range r ≤ LinearMap.range r') :
    orbitalAnn L r' ≤ orbitalAnn L r := by
  intro δ hδ
  change (orbitalTest L r').flip δ = 0 at hδ
  change (orbitalTest L r).flip δ = 0
  ext f
  obtain ⟨g,hg⟩ := hr (LinearMap.mem_range_self r f)
  change δ.val (r f) = 0
  rw [← hg]
  exact DFunLike.congr_fun hδ g

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X Y M N : SourceSpace F}

/-- Two normalizer elements with the same point map and the same character
value act in the same way on the orbital quotient of the Levi space. -/
private lemma action (c : X.D.Coherent) (c' : Y.D.Coherent)
    {U : SourceLevi X M} {V : SourceLevi Y M} {m : rationalPoints X.G} {n : rationalPoints Y.G}
    (u : U.Normalizer m) (v : V.Normalizer n) (hw : X.D.ω m = Y.D.ω n) (he : u.point = v.point) :
    u.act c = v.act c' := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨f,rfl⟩ := M.tests.kernel.mkQ_surjective x
  change SchwartzBruhat (rationalPoints M.G) at f
  change M.tests.classOf (u.tests f) = M.tests.classOf (v.tests f)
  apply congrArg M.tests.classOf
  change u.tests f = v.tests f
  ext a
  change (X.D.ω m : ℂ) * f (u.point a) = (Y.D.ω n : ℂ) * f (v.point a)
  rw [hw,he]

/-- An orbital row of a normalized constant term at a regular point that is
the rational conjugate by `g` of a regular point of another Levi space is that
row times `ω(g)⁻¹`. -/
private lemma row (c : X.D.Coherent) (d : DescentLaws.{u})
    (U : SourceLevi X M) (V : SourceLevi X N) (q : U.L.regular) (s : V.L.regular)
    (g : rationalPoints X.G) (hg : (rationalTwist X.α).conj g (V.L.ambient s).val =
      (U.L.ambient q).val) (x : X.tests.Q) :
    M.tests.eval q.val (U.constant d x) =
      ((X.D.ω g)⁻¹ : ℂˣ).val * N.tests.eval s.val (V.constant d x) := by
  have disc : DiscriminantConjugacyStatement.{u} := by
    intro K _ _ _ _ _ G _ _ α a y
    exact sqrtDiscriminant_conj α a y
  rw [U.eval, V.eval]
  exact Source.eval_conj c X.d disc orbitalCharacter _ _ g hg x

end CommonLevis

open CommonLevis

set_option maxHeartbeats 1600000 in
/-- MW II.3.1: under the geometric criterion, one subsystem class has the
prescribed restrictions at all selected Levi spaces; hence the images and the
annihilators on every geometric fibre compare. -/
theorem restrictionImage : RestrictionImageStatement.{u,w,z} := by
  classical
  intro F _ _ _ _ _ d X Z A T _ _ C germs finite cx c P hp B hw hm hi
  have lift (x : X.tests.Q) : ∃ y, ∀ p : P, (Z.sourceLevi p).constant d y = (B p).constant d x := by
    let target (n : ℕ) := ∃ y, ∀ p : P, n ≤ A.degree p →
      (Z.sourceLevi p).constant d y = (B p).constant d x
    obtain ⟨N,hN⟩ := A.bounded
    suffices h : target 0 by
      obtain ⟨y,hy⟩ := h
      exact ⟨y,fun p => hy p (Nat.zero_le _)⟩
    refine Nat.decreasingInduction (motive := fun n _ => target n) ?_
      ⟨0, fun p h => False.elim (not_lt_of_ge h (hN p))⟩ (Nat.zero_le N)
    rintro n _ ⟨y,hy⟩
    let a (p : P) := (B p).constant d x - (Z.sourceLevi p).constant d y
    have cusp (p : P) (he : A.degree p = n) : a p ∈ (A.grading d).cusp p := by
      constructor
      · refine (Submodule.mem_iInf _).mpr ?_
        intro k
        obtain ⟨D,h,inc⟩ := hi p k
        change (A.embedding p k).constant d (a p) = 0
        apply SourceRestriction.eq_of_eval (L := D) (A.source p k).d d.separation
        intro q
        obtain ⟨r,hr,s,hs,hq,g,g',ew,ex,ez⟩ := inc q
        have ex' : (rationalTwist X.α).conj g ((B r).L.ambient s).val =
            ((B p).L.ambient ⟨_,h.upper q⟩).val := by rw [h.ambient]; exact ex
        rw [map_zero, (A.embedding p k).eval d ⟨_, h.regular q⟩]
        change (Z.M p).tests.eval (h.intermediate q) (_ - _) = 0
        rw [map_sub]
        apply sub_eq_zero.mpr
        refine (row cx d (B p) (B r) ⟨_,h.upper q⟩ s g ex' x).trans ?_
        refine Eq.trans ?_ (row c d (Z.sourceLevi p) (Z.sourceLevi r) ⟨_,hq⟩ ⟨_,hs⟩ g' ez y).symm
        rw [ew, hy r (lt_of_eq_of_lt he.symm hr)]
      · intro u hu
        obtain ⟨m,rfl⟩ := (show u ∈ (SourceLevi.Normalizer.representation c
            (Z.sourceLevi p).normalizerChart).range by
          rw [← (Z.sourceLevi p).weylAction_range c]
          exact hw p hu)
        obtain ⟨m',ew,et⟩ := hm p m
        let vz := (Z.sourceLevi p).normalizerChart m
        let vx := (B p).normalizerChart m'
        change vz.act c (_ - _) = _
        rw [map_sub, vz.constant c d, ← action cx c vx vz ew et, vx.constant cx d]
    let R := {p // p ∈ A.reps ∧ A.degree p = n}
    let b (p : R) : (A.grading d).cusp p.val :=
      if h : p.val ∈ P then ⟨a ⟨_,h⟩,cusp ⟨_,h⟩ p.property.2⟩ else 0
    obtain ⟨v,hv,hb⟩ := (A.grading d).lift C d germs finite n b
    refine ⟨v + y, fun p hn => ?_⟩
    rw [map_add]
    rcases hn.eq_or_lt with h | h
    · let i : R := ⟨p,hp p.property,h.symm⟩
      have eb : (Z.sourceLevi p).constant d v = a p := by
        refine (hb i).trans ?_
        dsimp only [b, i]
        rw [dite_eq_left p.property]
      rw [eb]
      exact sub_add_cancel _ _
    · rw [hv p h, zero_add, hy p h]
  refine ⟨lift,fun p => ?_⟩
  have h : LinearMap.range ((B p).constant d) ≤ LinearMap.range ((Z.sourceLevi p).constant d) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := lift x
    exact ⟨y,hy p⟩
  exact ⟨h,fun L => orbitalAnn_mono (A := (Z.M p).tests) L h⟩

end Langlands.Stabilization.Local.Weighted.Expansions
