import Langlands.Representation.Aubert.Twisted.IndexTwoPieces
import Langlands.Representation.Aubert.General.TerminalLinear

/-! Irreducibility of the terminal cokernel of an index-two extension. -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General

universe uI uX uV

section Additive

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uX} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable {P M U : Finset ι → Subgroup G}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable {A B C : SmoothRep.{0, uX, max uX uV} ℂ G}

theorem terminalMap_add (φ ψ : A ⟶ B) (k : ℕ)
    (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    Complex.terminalMap P M U h hclosed hδ hP hU (φ + ψ) k y =
      Complex.terminalMap P M U h hclosed hδ hP hU φ k y +
        Complex.terminalMap P M U h hclosed hδ hP hU ψ k y :=
  congrArg (fun f => SmoothRep.hom f y)
    ((Complex.terminalFunctor.{uI, uX, uV} P M U h hclosed hδ hP hU k).map_add
      (f := φ) (g := ψ))

theorem terminalMap_zero (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    Complex.terminalMap P M U h hclosed hδ hP hU (0 : A ⟶ B) k y = 0 :=
  congrArg (fun f => SmoothRep.hom f y)
    ((Complex.terminalFunctor.{uI, uX, uV} P M U h hclosed hδ hP hU k).map_zero A B)

theorem terminalMap_id_apply (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    Complex.terminalMap P M U h hclosed hδ hP hU (𝟙 A) k y = y := by
  rw [Complex.terminalMap_id]
  rfl

theorem terminalMap_comp_apply (φ : A ⟶ B) (ψ : B ⟶ C) (k : ℕ)
    (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    Complex.terminalMap P M U h hclosed hδ hP hU (φ ≫ ψ) k y =
      Complex.terminalMap P M U h hclosed hδ hP hU ψ k
        (Complex.terminalMap P M U h hclosed hδ hP hU φ k y) := by
  rw [Complex.terminalMap_comp]
  rfl

end Additive

section Terminal

variable {ι : Type uI} [Fintype ι] [LinearOrder ι]
variable {X : Type uX} [Group X] [TopologicalSpace X] {H : Subgroup X} (D : IndexTwo H)
  [LocallyCompactSpace H] [NonarchimedeanGroup H]
variable {P M U : Finset ι → Subgroup H}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set H))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (F : FamilyTwist P M U) (hF : ∀ g, F.θ g = D.conjugation g)
  (ha : Function.Involutive F.a)
variable (A : SmoothRep.{0, uX, max uX uV} ℂ H) (E : A →ₗ[ℂ] A)
  (hE : ∀ (g : H) (v : A), E (A.representation g v) = A.representation (F.θ g) (E v))
  (hEE : ∀ v, E (E v) = v)

/-- The representation of `X` on `A` in which `ε` acts by `E`. -/
abbrev extension : Representation ℂ X A :=
  D.extend A.representation E (fun g v => (hE g v).trans (by rw [hF])) hEE

variable {A}

/-- A morphism into `A`, as an intertwiner into the restriction of `extension`. -/
def restrictHom {W : SmoothRep.{0, uX, max uX uV} ℂ H} (j : W ⟶ A) :
    W.representation.IntertwiningMap ((extension D F hF A E hE hEE).comp H.subtype) where
  toLinearMap := (SmoothRep.hom j).toLinearMap
  isIntertwining' g := LinearMap.ext fun w => by
    exact (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom j) g w).trans
      (D.extend_apply_of_mem A.representation E (fun g v => (hE g v).trans (by rw [hF])) hEE
        g _).symm

omit [Fintype ι] [LinearOrder ι] [LocallyCompactSpace H] [NonarchimedeanGroup H] in
/-- A bijective column of `j` splits `A` as `j(W) ⊕ E j(W)`: the first coordinate
is a morphism `p` with `p ∘ j = 1`, `p ∘ E ∘ j = 0` and `j p + E j p E = 1`. -/
theorem exists_splitting {W : SmoothRep.{0, uX, max uX uV} ℂ H} (j : W ⟶ A)
    (hb : Function.Bijective (D.column (extension D F hF A E hE hEE) (restrictHom D F hF E hE hEE j))) :
    ∃ p : A ⟶ W, (∀ w, SmoothRep.hom p (SmoothRep.hom j w) = w) ∧
      (∀ w, SmoothRep.hom p (E (SmoothRep.hom j w)) = 0) ∧
      (∀ v, SmoothRep.hom j (SmoothRep.hom p v) + E (SmoothRep.hom j (SmoothRep.hom p (E v))) = v) := by
  set σ := extension D F hF A E hE hEE
  set j' := restrictHom D F hF E hE hEE j
  let c := LinearEquiv.ofBijective (D.column σ j') hb
  have hc (x y : W) : c.symm (D.column σ j' (x, y)) = (x, y) := c.symm_apply_apply (x, y)
  have hcol (v : A) : D.column σ j' (c.symm v) = v := c.apply_symm_apply v
  have hσε (v : A) : σ D.ε v = E v := D.extend_epsilon _ _ _ _ v
  have hσH (g : H) (v : A) : σ g v = A.representation g v := D.extend_apply_of_mem _ _ _ _ g v
  let p₀ : A →ₗ[ℂ] W := LinearMap.fst ℂ W W ∘ₗ c.symm.toLinearMap
  have hp₀ (x y : W) : p₀ (D.column σ j' (x, y)) = x := by
    change (c.symm (D.column σ j' (x, y))).1 = x
    rw [hc]
  let p : A ⟶ W := SmoothRep.ofHom
    { toLinearMap := p₀
      isIntertwining' := fun g => LinearMap.ext fun v => by
        obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
        change p₀ (A.representation g (D.column σ j' (x, y))) =
          W.representation g (p₀ (D.column σ j' (x, y)))
        rw [← hσH, D.column_act σ j', hp₀, hp₀] }
  have hj0 (w : W) : D.column σ j' (w, 0) = SmoothRep.hom j w := by
    rw [D.column_apply, map_zero, map_zero, add_zero]
    rfl
  have hj1 (w : W) : D.column σ j' (0, w) = E (SmoothRep.hom j w) := by
    rw [D.column_apply, map_zero, zero_add, hσε]
    rfl
  refine ⟨p, fun w => ?_, fun w => ?_, fun v => ?_⟩
  · change p₀ (SmoothRep.hom j w) = w
    rw [← hj0, hp₀]
  · change p₀ (E (SmoothRep.hom j w)) = 0
    rw [← hj1, hp₀]
  · obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
    change SmoothRep.hom j (p₀ (D.column σ j' (x, y))) +
      E (SmoothRep.hom j (p₀ (E (D.column σ j' (x, y))))) = D.column σ j' (x, y)
    rw [← hσε (D.column σ j' (x, y)), D.column_swap σ j', hp₀, hp₀, D.column_apply, hσε]
    rfl

include D hF ha hEE in
/-- The terminal splitting: if `j p + E j p E = 1` on `A`, then `J Q + T J Q T = 1`
on the terminal cokernel, where `J`, `Q` are the terminal maps of `j`, `p` and `T`
is the terminal twist of `E`. -/
theorem terminal_split {W : SmoothRep.{0, uX, max uX uV} ℂ H} (j : W ⟶ A) (p : A ⟶ W)
    (hsum : ∀ v, SmoothRep.hom j (SmoothRep.hom p v) +
      E (SmoothRep.hom j (SmoothRep.hom p (E v))) = v) (k : ℕ)
    (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    Complex.terminalMap P M U h hclosed hδ hP hU j k
        (Complex.terminalMap P M U h hclosed hδ hP hU p k y) +
      terminalTwist h hclosed hδ hP hU F A A E hE k
        (Complex.terminalMap P M U h hclosed hδ hP hU j k
          (Complex.terminalMap P M U h hclosed hδ hP hU p k
            (terminalTwist h hclosed hδ hP hU F A A E hE k y))) = y := by
  set J := Complex.terminalMap P M U h hclosed hδ hP hU j k
  set Q := Complex.terminalMap P M U h hclosed hδ hP hU p k
  set T := terminalTwist h hclosed hδ hP hU F A A E hE k
  have hTT (y : Complex.Terminal P M U h hclosed hδ hP hU A k) : T (T y) = y :=
    terminalTwist_terminalTwist h hclosed hδ hP hU F A A E hE E hE (theta_theta D F hF) ha hEE k y
  have hm (g : H) (v : A) : (E ∘ₗ (SmoothRep.hom (p ≫ j)).toLinearMap ∘ₗ E)
      (A.representation g v) = A.representation g
        ((E ∘ₗ (SmoothRep.hom (p ≫ j)).toLinearMap ∘ₗ E) v) := by
    change E (SmoothRep.hom (p ≫ j) (E (A.representation g v))) =
      A.representation g (E (SmoothRep.hom (p ≫ j) (E v)))
    rw [hE, Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom (p ≫ j)) _ _, hE,
      theta_theta D F hF]
  let m : A ⟶ A := SmoothRep.ofHom
    { toLinearMap := E ∘ₗ (SmoothRep.hom (p ≫ j)).toLinearMap ∘ₗ E
      isIntertwining' := fun g => LinearMap.ext (hm g) }
  have hsum' : p ≫ j + m = 𝟙 A := by
    rw [← SmoothRep.ofHom_hom (p ≫ j + m), ← SmoothRep.ofHom_hom (𝟙 A)]
    congr 1
    exact Representation.IntertwiningMap.ext (LinearMap.ext hsum)
  have hTm (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
      Complex.terminalMap P M U h hclosed hδ hP hU m k y = T (J (Q (T y))) := by
    have h3 : J (Q (T y)) = T (Complex.terminalMap P M U h hclosed hδ hP hU m k y) := by
      have := terminalMap_terminalTwist h hclosed hδ hP hU F A A E hE E hE m (p ≫ j)
        (fun v => by
          change SmoothRep.hom (p ≫ j) (E v) = E (E (SmoothRep.hom (p ≫ j) (E v)))
          rw [hEE]) k y
      rw [terminalMap_comp_apply] at this
      exact this
    calc Complex.terminalMap P M U h hclosed hδ hP hU m k y
        = T (T (Complex.terminalMap P M U h hclosed hδ hP hU m k y)) := (hTT _).symm
      _ = T (J (Q (T y))) := by rw [h3]
  have h4 := terminalMap_add h hclosed hδ hP hU (p ≫ j) m k y
  rw [hsum', terminalMap_id_apply, terminalMap_comp_apply, hTm] at h4
  exact h4.symm

include D hF ha hEE in
/-- The terminal column: with a splitting `p` of `j` as in `exists_splitting`,
`(x, y) ↦ J x + T (J y)` is bijective, where `J` is the terminal map of `j` and
`T` the terminal twist of `E`. -/
theorem terminalColumn_bijective {W : SmoothRep.{0, uX, max uX uV} ℂ H} (j : W ⟶ A) (p : A ⟶ W)
    (hpj : ∀ w, SmoothRep.hom p (SmoothRep.hom j w) = w)
    (hpEj : ∀ w, SmoothRep.hom p (E (SmoothRep.hom j w)) = 0)
    (hsum : ∀ v, SmoothRep.hom j (SmoothRep.hom p v) +
      E (SmoothRep.hom j (SmoothRep.hom p (E v))) = v) (k : ℕ) :
    Function.Bijective (fun y : Complex.Terminal P M U h hclosed hδ hP hU W k ×
        Complex.Terminal P M U h hclosed hδ hP hU W k =>
      Complex.terminalMap P M U h hclosed hδ hP hU j k y.1 +
        terminalTwist h hclosed hδ hP hU F A A E hE k
          (Complex.terminalMap P M U h hclosed hδ hP hU j k y.2)) := by
  set J := Complex.terminalMap P M U h hclosed hδ hP hU j k
  set Q := Complex.terminalMap P M U h hclosed hδ hP hU p k
  set T := terminalTwist h hclosed hδ hP hU F A A E hE k
  have hTT (y : Complex.Terminal P M U h hclosed hδ hP hU A k) : T (T y) = y :=
    terminalTwist_terminalTwist h hclosed hδ hP hU F A A E hE E hE (theta_theta D F hF) ha hEE k y
  have hQJ (y : Complex.Terminal P M U h hclosed hδ hP hU W k) : Q (J y) = y := by
    have hm : j ≫ p = 𝟙 W := by
      rw [← SmoothRep.ofHom_hom (j ≫ p), ← SmoothRep.ofHom_hom (𝟙 W)]
      congr 1
      exact Representation.IntertwiningMap.ext (LinearMap.ext hpj)
    change Q (J y) = y
    rw [← terminalMap_comp_apply, hm, terminalMap_id_apply]
  have hEj (g : H) (w : W) : (E ∘ₗ (SmoothRep.hom j).toLinearMap) (W.representation g w) =
      A.representation (F.θ g) ((E ∘ₗ (SmoothRep.hom j).toLinearMap) w) := by
    change E (SmoothRep.hom j (W.representation g w)) = _
    rw [Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom j) g w, hE]
    rfl
  have hpE (g : H) (v : A) : ((SmoothRep.hom p).toLinearMap ∘ₗ E) (A.representation g v) =
      W.representation (F.θ g) (((SmoothRep.hom p).toLinearMap ∘ₗ E) v) := by
    change SmoothRep.hom p (E (A.representation g v)) = _
    rw [hE, Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom p) _ _]
    rfl
  have hQTJ (y : Complex.Terminal P M U h hclosed hδ hP hU W k) : Q (T (J y)) = 0 := by
    have h1 := terminalMap_terminalTwist h hclosed hδ hP hU F W A
      (E ∘ₗ (SmoothRep.hom j).toLinearMap) hEj E hE j (𝟙 A) (fun _ => rfl) k y
    rw [terminalMap_id_apply] at h1
    have h2 := terminalMap_terminalTwist h hclosed hδ hP hU F W A
      (E ∘ₗ (SmoothRep.hom j).toLinearMap) hEj ((SmoothRep.hom p).toLinearMap ∘ₗ E) hpE
      (0 : W ⟶ A) p (fun w => by
        change SmoothRep.hom p (E (SmoothRep.hom j w)) =
          SmoothRep.hom p (E (SmoothRep.hom (0 : W ⟶ A) w))
        rw [hpEj]
        change 0 = SmoothRep.hom p (E 0)
        rw [map_zero, map_zero]) k y
    change Q (T (J y)) = 0
    rw [← h1]
    change Complex.terminalMap P M U h hclosed hδ hP hU p k _ = 0
    rw [h2, terminalMap_zero, map_zero]
  have hsplit (y : Complex.Terminal P M U h hclosed hδ hP hU A k) : J (Q (y)) + T (J (Q (T y))) = y :=
    terminal_split D h hclosed hδ hP hU F hF ha E hE hEE j p hsum k y
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z => (Q z, Q (T z)), fun y => ?_, fun z => ?_⟩
  · obtain ⟨y₁, y₂⟩ := y
    change (Q (J y₁ + T (J y₂)), Q (T (J y₁ + T (J y₂)))) = (y₁, y₂)
    rw [map_add, map_add, map_add, hTT, hQJ, hQJ, hQTJ, hQTJ, add_zero, zero_add]
  · exact hsplit z

/-- The terminal map of `j`, as an intertwiner into the restriction of the extended
terminal representation. -/
def terminalRestrictHom {W : SmoothRep.{0, uX, max uX uV} ℂ H} (j : W ⟶ A) (k : ℕ) :
    (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k).IntertwiningMap
      ((terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).comp H.subtype) where
  toLinearMap := (Complex.terminalMap P M U h hclosed hδ hP hU j k).toLinearMap
  isIntertwining' g := LinearMap.ext fun y => by
    change Complex.terminalMap P M U h hclosed hδ hP hU j k
        (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
      terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k (g : X)
        (Complex.terminalMap P M U h hclosed hδ hP hU j k y)
    rw [terminalExtension_apply_of_mem]
    exact Representation.IntertwiningMap.isIntertwining _ _ _ g y

/-- **Irreducibility of the terminal cokernel.** Let `extension A E` be irreducible
and admissible, and let `j : W → A` be a nonzero morphism from an irreducible
representation of `H`. If the terminal cokernel of `W` in degree `k` is irreducible
and admits a nonzero map `e` with `e ∘ ρ(g) = ρ(θ g) ∘ e` only when `W` does, then
the terminal cokernel of `A` in degree `k` is irreducible under `X`. -/
theorem terminalExtension_isIrreducible
    (hirr : (extension D F hF A E hE hEE).IsIrreducible)
    (hadm : IsAdmissible (extension D F hF A E hE hEE))
    {W : SmoothRep.{0, uX, max uX uV} ℂ H} (hW : W.IsIrreducible) (j : W ⟶ A) (hj : j ≠ 0)
    (k : ℕ)
    (hsimple : (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k).IsIrreducible)
    (hconj : ∀ e : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
        Complex.Terminal P M U h hclosed hδ hP hU W k,
      (∀ (g : H) y, e (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU W k (D.conjugation g) (e y)) →
      e ≠ 0 → ∃ f : W →ₗ[ℂ] W,
        (∀ (g : H) w, f (W.representation g w) = W.representation (D.conjugation g) (f w)) ∧
          f ≠ 0) :
    (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).IsIrreducible := by
  have : Representation.IsIrreducible W.representation := hW
  have hj' : SmoothRep.hom j ≠ 0 := fun h0 => hj (by
    rw [← SmoothRep.ofHom_hom j, h0]
    rfl)
  have inj := (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom j)).resolve_right hj'
  by_cases hs : Function.Surjective (SmoothRep.hom j)
  · -- The restriction of `A` to `H` is irreducible.
    let e := (SmoothRep.hom j).ofBijective ⟨inj, hs⟩
    let i : A ⟶ W := SmoothRep.ofHom e.symm.toIntertwiningMap
    have hij : j ≫ i = 𝟙 W := by
      rw [← SmoothRep.ofHom_hom (j ≫ i), ← SmoothRep.ofHom_hom (𝟙 W)]
      congr 1
      exact Representation.IntertwiningMap.ext (LinearMap.ext fun w => e.symm_apply_apply w)
    have hji : i ≫ j = 𝟙 A := by
      rw [← SmoothRep.ofHom_hom (i ≫ j), ← SmoothRep.ofHom_hom (𝟙 A)]
      congr 1
      exact Representation.IntertwiningMap.ext (LinearMap.ext fun v => e.apply_symm_apply v)
    let t := (Complex.terminalMap P M U h hclosed hδ hP hU j k).ofBijective
      (Function.bijective_iff_has_inverse.mpr
        ⟨Complex.terminalMap P M U h hclosed hδ hP hU i k,
          fun y => by
            change Complex.terminalMap P M U h hclosed hδ hP hU i k
              (Complex.terminalMap P M U h hclosed hδ hP hU j k y) = y
            rw [← terminalMap_comp_apply, hij, terminalMap_id_apply],
          fun y => by
            change Complex.terminalMap P M U h hclosed hδ hP hU j k
              (Complex.terminalMap P M U h hclosed hδ hP hU i k y) = y
            rw [← terminalMap_comp_apply, hji, terminalMap_id_apply]⟩)
    have hA := Clifford.isIrreducible_of_equiv t hsimple
    have hA' : Representation.IsIrreducible
        ((terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).comp H.subtype) := by
      rw [terminalExtension, IndexTwo.extend_comp_subtype]
      exact hA
    exact IndexTwo.isIrreducible_of_comp _ hA'
  · -- The restriction is `W ⊕ (W ∘ θ)`.
    have hb := D.column_bijective (extension D F hF A E hE hEE) hirr hW
      (restrictHom D F hF E hE hEE j) (fun h0 => hj' (Representation.IntertwiningMap.ext
        (LinearMap.ext fun w => by
          have := congrArg (fun f => f w) h0
          exact this))) hs
    obtain ⟨p, hpj, hpEj, hsum⟩ := exists_splitting D F hF E hE hEE j hb
    have htb := terminalColumn_bijective D h hclosed hδ hP hU F hF ha E hE hEE j p hpj hpEj hsum k
    set σ := terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k
    set J' := terminalRestrictHom D h hclosed hδ hP hU F hF ha E hE hEE j k
    have hcol : (D.column σ J' : _ → _) = fun y =>
        Complex.terminalMap P M U h hclosed hδ hP hU j k y.1 +
          terminalTwist h hclosed hδ hP hU F A A E hE k
            (Complex.terminalMap P M U h hclosed hδ hP hU j k y.2) := by
      funext y
      rw [D.column_apply, terminalExtension_epsilon]
      rfl
    have htb' : Function.Bijective (D.column σ J') := by
      rw [hcol]
      exact htb
    refine D.isIrreducible_of_column σ hsimple J' htb' fun e he => ?_
    by_contra hne
    obtain ⟨f, hf, hf0⟩ := hconj e he hne
    exact hf0 (D.eq_zero_of_column (extension D F hF A E hE hEE) hirr hadm
      (restrictHom D F hF E hE hEE j) hb f hf)

end Terminal

end Langlands.Aubert.Twisted
