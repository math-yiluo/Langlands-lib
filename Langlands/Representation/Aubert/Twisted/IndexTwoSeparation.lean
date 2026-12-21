import Langlands.Representation.Aubert.Twisted.IndexTwoTerminal
import Langlands.Representation.Aubert.Twisted.IndexTwoTransport

/-! Separation of isomorphism classes by the terminal cokernel of an index-two
extension. -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General

universe uI uX uV

section Separation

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
variable {A : SmoothRep.{0, uX, max uX uV} ℂ H} (E : A →ₗ[ℂ] A)
  (hE : ∀ (g : H) (v : A), E (A.representation g v) = A.representation (F.θ g) (E v))
  (hEE : ∀ v, E (E v) = v)
variable {B : SmoothRep.{0, uX, max uX uV} ℂ H} (E' : B →ₗ[ℂ] B)
  (hE' : ∀ (g : H) (v : B), E' (B.representation g v) = B.representation (F.θ g) (E' v))
  (hEE' : ∀ v, E' (E' v) = v)

omit [Fintype ι] [LinearOrder ι] [LocallyCompactSpace H] [NonarchimedeanGroup H] in
theorem hom_injective {W : SmoothRep.{0, uX, max uX uV} ℂ H} (hW : W.IsIrreducible)
    (j : W ⟶ A) (hj : j ≠ 0) : Function.Injective (SmoothRep.hom j) := by
  have : Representation.IsIrreducible W.representation := hW
  refine (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom j)).resolve_right
    fun h0 => hj ?_
  rw [← SmoothRep.ofHom_hom j, h0]
  rfl

include ha in
/-- A nonzero morphism `j` from an irreducible representation of `H` into an
irreducible extension `A` has a retraction `p`, and the terminal maps of `p` and of
`p` after the terminal twist detect zero in every degree. -/
theorem exists_retraction
    (hirr : (extension D F hF A E hE hEE).IsIrreducible)
    {W : SmoothRep.{0, uX, max uX uV} ℂ H} (hW : W.IsIrreducible) (j : W ⟶ A) (hj : j ≠ 0) :
    ∃ p : A ⟶ W, (∀ w, SmoothRep.hom p (SmoothRep.hom j w) = w) ∧
      ∀ (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k),
        Complex.terminalMap P M U h hclosed hδ hP hU p k y = 0 →
        Complex.terminalMap P M U h hclosed hδ hP hU p k
          (terminalTwist h hclosed hδ hP hU F A A E hE k y) = 0 → y = 0 := by
  have inj := hom_injective hW j hj
  by_cases hs : Function.Surjective (SmoothRep.hom j)
  · let e := (SmoothRep.hom j).ofBijective ⟨inj, hs⟩
    let i : A ⟶ W := SmoothRep.ofHom e.symm.toIntertwiningMap
    have hji : i ≫ j = 𝟙 A := by
      rw [← SmoothRep.ofHom_hom (i ≫ j), ← SmoothRep.ofHom_hom (𝟙 A)]
      congr 1
      exact Representation.IntertwiningMap.ext (LinearMap.ext fun v => e.apply_symm_apply v)
    refine ⟨i, fun w => e.symm_apply_apply w, fun k y hy _ => ?_⟩
    calc y = Complex.terminalMap P M U h hclosed hδ hP hU j k
          (Complex.terminalMap P M U h hclosed hδ hP hU i k y) := by
          rw [← terminalMap_comp_apply, hji, terminalMap_id_apply]
      _ = 0 := by rw [hy, map_zero]
  · have hj' : SmoothRep.hom j ≠ 0 := fun h0 => hj (by
      rw [← SmoothRep.ofHom_hom j, h0]
      rfl)
    have hb := D.column_bijective (extension D F hF A E hE hEE) hirr hW
      (restrictHom D F hF E hE hEE j) (fun h0 => hj' (Representation.IntertwiningMap.ext
        (LinearMap.ext fun w => by
          have := congrArg (fun f => f w) h0
          exact this))) hs
    obtain ⟨p, hpj, -, hsum⟩ := exists_splitting D F hF E hE hEE j hb
    refine ⟨p, hpj, fun k y hy hTy => ?_⟩
    rw [← terminal_split D h hclosed hδ hP hU F hF ha E hE hEE j p hsum k y, hy, hTy]
    simp only [map_zero, add_zero]

/-- A linear map commuting with `H` intertwines the restrictions of two extensions
to `H`. -/
def restrictMap (φ : A →ₗ[ℂ] B)
    (hφ : ∀ (g : H) v, φ (A.representation g v) = B.representation g (φ v)) :
    Representation.IntertwiningMap ((extension D F hF A E hE hEE).comp H.subtype)
      ((extension D F hF B E' hE' hEE').comp H.subtype) where
  toLinearMap := φ
  isIntertwining' g := LinearMap.ext fun v => by
    change φ (extension D F hF A E hE hEE g v) = extension D F hF B E' hE' hEE' g (φ v)
    rw [D.extend_apply_of_mem, D.extend_apply_of_mem]
    exact hφ g v

include ha in
/-- **Separation up to the quotient character.** Let `A`, `B` be irreducible
extensions containing irreducible representations `W`, `W'` of `H`. Assume that a
nonzero map between the terminal cokernels of `W` and `W'` in degree `k`, either
`H`-equivariant or semilinear along the conjugation, comes from a nonzero map
`W → W'` of the same kind. If the terminal cokernels of `A` and `B` in degree `k`
are isomorphic under `X`, then `A` is isomorphic to `B` or to its twist by the
quotient character. -/
theorem terminalExtension_equiv_or
    (hirr : (extension D F hF A E hE hEE).IsIrreducible)
    (hirr' : (extension D F hF B E' hE' hEE').IsIrreducible)
    {W W' : SmoothRep.{0, uX, max uX uV} ℂ H} (hW : W.IsIrreducible) (hW' : W'.IsIrreducible)
    (j : W ⟶ A) (hj : j ≠ 0) (j' : W' ⟶ B) (hj' : j' ≠ 0) (k : ℕ)
    (hnt : Nontrivial (Complex.Terminal P M U h hclosed hδ hP hU W k))
    (hsep : ∀ f : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
        Complex.Terminal P M U h hclosed hδ hP hU W' k,
      (∀ (g : H) y, f (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k g (f y)) →
      f ≠ 0 → ∃ φ : W →ₗ[ℂ] W',
        (∀ (g : H) w, φ (W.representation g w) = W'.representation g (φ w)) ∧ φ ≠ 0)
    (hsep' : ∀ f : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
        Complex.Terminal P M U h hclosed hδ hP hU W' k,
      (∀ (g : H) y, f (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k (D.conjugation g) (f y)) →
      f ≠ 0 → ∃ φ : W →ₗ[ℂ] W',
        (∀ (g : H) w, φ (W.representation g w) = W'.representation (D.conjugation g) (φ w)) ∧
          φ ≠ 0)
    (e : (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).Equiv
      (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k)) :
    Nonempty ((extension D F hF A E hE hEE).Equiv (extension D F hF B E' hE' hEE')) ∨
      Nonempty ((extension D F hF A E hE hEE).Equiv
        (Langlands.twist D.character (extension D F hF B E' hE' hEE'))) := by
  obtain ⟨p, hpj, -⟩ := exists_retraction D h hclosed hδ hP hU F hF ha E hE hEE hirr hW j hj
  obtain ⟨p', -, hdet⟩ :=
    exists_retraction D h hclosed hδ hP hU F hF ha E' hE' hEE' hirr' hW' j' hj'
  have injj' := hom_injective hW' j' hj'
  let J := Complex.terminalMap P M U h hclosed hδ hP hU j k
  let Q := Complex.terminalMap P M U h hclosed hδ hP hU p k
  let Q' := Complex.terminalMap P M U h hclosed hδ hP hU p' k
  let T' := terminalTwist h hclosed hδ hP hU F B B E' hE' k
  let ψ : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
      Complex.Terminal P M U h hclosed hδ hP hU B k :=
    e.toIntertwiningMap.toLinearMap ∘ₗ J.toLinearMap
  have hψ (g : H) (y : Complex.Terminal P M U h hclosed hδ hP hU W k) :
      ψ (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU B k g (ψ y) := by
    change e.toIntertwiningMap (J (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y)) =
      Complex.terminalRepresentation P M U h hclosed hδ hP hU B k g (e.toIntertwiningMap (J y))
    rw [Representation.IntertwiningMap.isIntertwining _ _ J g y,
      ← terminalExtension_apply_of_mem D h hclosed hδ hP hU F hF ha A E hE hEE k g,
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap,
      terminalExtension_apply_of_mem]
  have hQJ (y : Complex.Terminal P M U h hclosed hδ hP hU W k) : Q (J y) = y := by
    have hm : j ≫ p = 𝟙 W := by
      rw [← SmoothRep.ofHom_hom (j ≫ p), ← SmoothRep.ofHom_hom (𝟙 W)]
      congr 1
      exact Representation.IntertwiningMap.ext (LinearMap.ext hpj)
    show Complex.terminalMap P M U h hclosed hδ hP hU p k
      (Complex.terminalMap P M U h hclosed hδ hP hU j k y) = y
    rw [← terminalMap_comp_apply, hm, terminalMap_id_apply]
  obtain ⟨y₀, hy₀⟩ := @exists_ne _ hnt (0 : Complex.Terminal P M U h hclosed hδ hP hU W k)
  have hψ₀ : ψ y₀ ≠ 0 := by
    intro h0
    apply hy₀
    have h1 : J y₀ = 0 := e.toLinearEquiv.injective
      ((show e.toLinearEquiv (J y₀) = 0 from h0).trans e.toLinearEquiv.map_zero.symm)
    rw [← hQJ y₀, h1, map_zero]
  have hne (f : A →ₗ[ℂ] B) (hf : ∀ (g : H) v, f (A.representation g v) = B.representation g (f v))
      (w : W) (hw : f (SmoothRep.hom j w) ≠ 0) :
      restrictMap D F hF E hE hEE E' hE' hEE' f hf ≠ 0 := fun h0 =>
    hw (by
      have := congrArg (fun φ => φ (SmoothRep.hom j w)) h0
      exact this)
  by_cases hc : Q' (ψ y₀) = 0
  · -- The image meets the second summand: use the semilinear separation.
    have hc' : Q' (T' (ψ y₀)) ≠ 0 := fun h1 => hψ₀ (hdet k _ hc h1)
    let f := Q'.toLinearMap ∘ₗ T' ∘ₗ ψ
    have hf (g : H) (y : Complex.Terminal P M U h hclosed hδ hP hU W k) :
        f (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
          Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k (D.conjugation g) (f y) := by
      change Q' (T' (ψ _)) = _
      rw [hψ]
      have h2 := terminalTwist_representation h hclosed hδ hP hU F B B E' hE' k g (ψ y)
      rw [hF] at h2
      exact (congrArg Q' h2).trans (Representation.IntertwiningMap.isIntertwining _ _ Q' _ _)
    obtain ⟨φ, hφ, hφ0⟩ := hsep' f hf fun h0 => hc' (by
      have := congrArg (fun φ => φ y₀) h0
      exact this)
    obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ0 (LinearMap.ext hall)
    let φ' : A →ₗ[ℂ] B :=
      E' ∘ₗ (SmoothRep.hom j').toLinearMap ∘ₗ φ ∘ₗ (SmoothRep.hom p).toLinearMap
    have hφ' (g : H) (v : A) : φ' (A.representation g v) = B.representation g (φ' v) := by
      change E' (SmoothRep.hom j' (φ (SmoothRep.hom p (A.representation g v)))) =
        B.representation g (E' (SmoothRep.hom j' (φ (SmoothRep.hom p v))))
      rw [Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom p), hφ,
        Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom j'), hE', hF,
        D.conjugation_conjugation]
    refine D.equiv_or_equiv_twist _ _ hirr hirr' (restrictMap D F hF E hE hEE E' hE' hEE' φ' hφ')
      (hne φ' hφ' w ?_)
    change E' (SmoothRep.hom j' (φ (SmoothRep.hom p (SmoothRep.hom j w)))) ≠ 0
    rw [hpj]
    intro h0
    apply hw
    apply injj'
    rw [map_zero, ← hEE' (SmoothRep.hom j' (φ w)), h0, map_zero]
  · -- The image meets the first summand: use the equivariant separation.
    let f := Q'.toLinearMap ∘ₗ ψ
    have hf (g : H) (y : Complex.Terminal P M U h hclosed hδ hP hU W k) :
        f (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
          Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k g (f y) := by
      change Q' (ψ _) = _
      rw [hψ]
      exact Representation.IntertwiningMap.isIntertwining _ _ Q' _ _
    obtain ⟨φ, hφ, hφ0⟩ := hsep f hf fun h0 => hc (by
      have := congrArg (fun φ => φ y₀) h0
      exact this)
    obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ0 (LinearMap.ext hall)
    let φ' : A →ₗ[ℂ] B := (SmoothRep.hom j').toLinearMap ∘ₗ φ ∘ₗ (SmoothRep.hom p).toLinearMap
    have hφ' (g : H) (v : A) : φ' (A.representation g v) = B.representation g (φ' v) := by
      change SmoothRep.hom j' (φ (SmoothRep.hom p (A.representation g v))) =
        B.representation g (SmoothRep.hom j' (φ (SmoothRep.hom p v)))
      rw [Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom p), hφ,
        Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom j')]
    refine D.equiv_or_equiv_twist _ _ hirr hirr' (restrictMap D F hF E hE hEE E' hE' hEE' φ' hφ')
      (hne φ' hφ' w ?_)
    change SmoothRep.hom j' (φ (SmoothRep.hom p (SmoothRep.hom j w))) ≠ 0
    rw [hpj]
    intro h0
    exact hw (injj' (h0.trans (map_zero _).symm))

include ha in
/-- If a nonzero morphism `j'` from an irreducible `W'` into `B` is onto and the terminal
cokernel of `W'` in degree `k` is irreducible, then the terminal cokernel of `B` is
irreducible under `H`. -/
theorem terminalExtension_comp_isIrreducible
    {W' : SmoothRep.{0, uX, max uX uV} ℂ H} (hW' : W'.IsIrreducible) (j' : W' ⟶ B) (hj' : j' ≠ 0)
    (hs : Function.Surjective (SmoothRep.hom j')) (k : ℕ)
    (hsimple' : (Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k).IsIrreducible) :
    Representation.IsIrreducible
      ((terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k).comp H.subtype) := by
  have inj := hom_injective hW' j' hj'
  let ej := (SmoothRep.hom j').ofBijective ⟨inj, hs⟩
  let i : B ⟶ W' := SmoothRep.ofHom ej.symm.toIntertwiningMap
  have hij : j' ≫ i = 𝟙 W' := by
    rw [← SmoothRep.ofHom_hom (j' ≫ i), ← SmoothRep.ofHom_hom (𝟙 W')]
    congr 1
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun w => ej.symm_apply_apply w)
  have hji : i ≫ j' = 𝟙 B := by
    rw [← SmoothRep.ofHom_hom (i ≫ j'), ← SmoothRep.ofHom_hom (𝟙 B)]
    congr 1
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun v => ej.apply_symm_apply v)
  let t := (Complex.terminalMap P M U h hclosed hδ hP hU j' k).ofBijective
    (Function.bijective_iff_has_inverse.mpr
      ⟨Complex.terminalMap P M U h hclosed hδ hP hU i k,
        fun y => by
          change Complex.terminalMap P M U h hclosed hδ hP hU i k
            (Complex.terminalMap P M U h hclosed hδ hP hU j' k y) = y
          rw [← terminalMap_comp_apply, hij, terminalMap_id_apply],
        fun y => by
          change Complex.terminalMap P M U h hclosed hδ hP hU j' k
            (Complex.terminalMap P M U h hclosed hδ hP hU i k y) = y
          rw [← terminalMap_comp_apply, hji, terminalMap_id_apply]⟩)
  have hB := Clifford.isIrreducible_of_equiv t hsimple'
  rw [terminalExtension, IndexTwo.extend_comp_subtype]
  exact hB

include ha in
/-- An isomorphism `A ≅ B ⊗ χ` of extensions and an isomorphism of their terminal
cokernels give an isomorphism of the terminal cokernel of `B` with its twist by the
quotient character `χ`. -/
theorem terminalExtension_twist_equiv (k : ℕ)
    (u : (extension D F hF A E hE hEE).Equiv
      (Langlands.twist D.character (extension D F hF B E' hE' hEE')))
    (e : (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).Equiv
      (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k)) :
    Nonempty ((terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k).Equiv
      (Langlands.twist D.character
        (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k))) := by
  -- The isomorphism `u : A ≅ B ⊗ χ` as a morphism of representations of `H`.
  have hu (g : H) (v : A) : u.toIntertwiningMap (A.representation g v) =
      B.representation g (u.toIntertwiningMap v) := by
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ u.toIntertwiningMap (g : X) v
    rw [show Langlands.twist D.character (extension D F hF B E' hE' hEE') (g : X)
        (u.toIntertwiningMap v) = (D.character (g : X) : ℂ) •
          extension D F hF B E' hE' hEE' (g : X) (u.toIntertwiningMap v) from rfl,
      D.character_of_mem g.2, Units.val_one, one_smul, D.extend_apply_of_mem,
      D.extend_apply_of_mem] at h1
    exact h1
  have hu' (g : H) (v : B) : u.symm.toIntertwiningMap (B.representation g v) =
      A.representation g (u.symm.toIntertwiningMap v) := by
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ u.symm.toIntertwiningMap (g : X) v
    rw [show Langlands.twist D.character (extension D F hF B E' hE' hEE') (g : X) v =
        (D.character (g : X) : ℂ) • extension D F hF B E' hE' hEE' (g : X) v from rfl,
      D.character_of_mem g.2, Units.val_one, one_smul, D.extend_apply_of_mem,
      D.extend_apply_of_mem] at h1
    exact h1
  let uA : A ⟶ B := SmoothRep.ofHom
    { toLinearMap := u.toIntertwiningMap.toLinearMap
      isIntertwining' := fun g => LinearMap.ext (hu g) }
  let uB : B ⟶ A := SmoothRep.ofHom
    { toLinearMap := u.symm.toIntertwiningMap.toLinearMap
      isIntertwining' := fun g => LinearMap.ext (hu' g) }
  have huBA : uA ≫ uB = 𝟙 A := by
    rw [← SmoothRep.ofHom_hom (uA ≫ uB), ← SmoothRep.ofHom_hom (𝟙 A)]
    congr 1
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun v => u.symm_apply_apply v)
  have huAB : uB ≫ uA = 𝟙 B := by
    rw [← SmoothRep.ofHom_hom (uB ≫ uA), ← SmoothRep.ofHom_hom (𝟙 B)]
    congr 1
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun v => u.apply_symm_apply v)
  have hεu (v : A) : SmoothRep.hom uA (E v) = (-E') (SmoothRep.hom uA v) := by
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ u.toIntertwiningMap D.ε v
    rw [show Langlands.twist D.character (extension D F hF B E' hE' hEE') D.ε
        (u.toIntertwiningMap v) = (D.character D.ε : ℂ) •
          extension D F hF B E' hE' hEE' D.ε (u.toIntertwiningMap v) from rfl,
      D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_smul,
      D.extend_epsilon, D.extend_epsilon] at h1
    exact h1
  have hT' (g : H) (v : B) :
      (-E') (B.representation g v) = B.representation (F.θ g) ((-E') v) := by
    simp only [LinearMap.neg_apply, map_neg, hE']
  -- The terminal map of `u`, a linear isomorphism of terminal cokernels.
  let tu : Complex.Terminal P M U h hclosed hδ hP hU A k ≃ₗ[ℂ]
      Complex.Terminal P M U h hclosed hδ hP hU B k :=
    { toLinearMap := (Complex.terminalMap P M U h hclosed hδ hP hU uA k).toLinearMap
      invFun := Complex.terminalMap P M U h hclosed hδ hP hU uB k
      left_inv := fun y => by
        change Complex.terminalMap P M U h hclosed hδ hP hU uB k
          (Complex.terminalMap P M U h hclosed hδ hP hU uA k y) = y
        rw [← terminalMap_comp_apply, huBA, terminalMap_id_apply]
      right_inv := fun y => by
        change Complex.terminalMap P M U h hclosed hδ hP hU uA k
          (Complex.terminalMap P M U h hclosed hδ hP hU uB k y) = y
        rw [← terminalMap_comp_apply, huAB, terminalMap_id_apply] }
  let L := e.symm.toLinearEquiv.trans tu
  refine ⟨Representation.Equiv.mk L fun x => LinearMap.ext fun y => ?_⟩
  refine D.map_of_epsilon (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k)
    (Langlands.twist D.character (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k))
    L.toLinearMap (fun g y => ?_) (fun y => ?_) x y
  · change Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap
        (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k (g : X) y)) =
      (D.character (g : X) : ℂ) •
        terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k (g : X)
          (Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap y))
    rw [Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap,
      D.character_of_mem g.2, Units.val_one, one_smul, terminalExtension_apply_of_mem,
      terminalExtension_apply_of_mem]
    exact Representation.IntertwiningMap.isIntertwining _ _
      (Complex.terminalMap P M U h hclosed hδ hP hU uA k) g _
  · have s1 := Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap D.ε y
    have s2 := congrArg (Complex.terminalMap P M U h hclosed hδ hP hU uA k) s1
    have s3 := terminalExtension_epsilon D h hclosed hδ hP hU F hF ha A E hE hEE k
      (e.symm.toIntertwiningMap y)
    have s4 := terminalMap_terminalTwist h hclosed hδ hP hU F A A E hE (-E') hT' uA uA hεu k
      (e.symm.toIntertwiningMap y)
    have s5 := terminalTwist_neg h hclosed hδ hP hU F B B E' hE' hT' k
      (Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap y))
    have s6 := terminalExtension_epsilon D h hclosed hδ hP hU F hF ha B E' hE' hEE' k
      (Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap y))
    have s7 : -terminalTwist h hclosed hδ hP hU F B B E' hE' k
          (Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap y)) =
        (D.character D.ε : ℂ) • terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k D.ε
          (Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap y)) := by
      have hc : ((D.character D.ε : ℂˣ) : ℂ) = -1 := by
        rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one]
      rw [hc, neg_one_smul]
      exact congrArg Neg.neg s6.symm
    change Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap
        (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k D.ε y)) =
      (D.character D.ε : ℂ) •
        terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k D.ε
          (Complex.terminalMap P M U h hclosed hδ hP hU uA k (e.symm.toIntertwiningMap y))
    exact (s2.trans ((congrArg (Complex.terminalMap P M U h hclosed hδ hP hU uA k) s3).trans
      (s4.trans s5))).trans s7

include ha in
/-- **Separation.** Under the hypotheses of `terminalExtension_equiv_or`, assume moreover
that the terminal cokernel of `W'` in degree `k` is irreducible and that of `B` is
admissible. If the terminal cokernels of `A` and `B` in degree `k` are isomorphic
under `X`, then `A` and `B` are isomorphic. -/
theorem terminalExtension_separation
    (hirr : (extension D F hF A E hE hEE).IsIrreducible)
    (hirr' : (extension D F hF B E' hE' hEE').IsIrreducible)
    {W W' : SmoothRep.{0, uX, max uX uV} ℂ H} (hW : W.IsIrreducible) (hW' : W'.IsIrreducible)
    (j : W ⟶ A) (hj : j ≠ 0) (j' : W' ⟶ B) (hj' : j' ≠ 0) (k : ℕ)
    (hnt : Nontrivial (Complex.Terminal P M U h hclosed hδ hP hU W k))
    (hsep : ∀ f : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
        Complex.Terminal P M U h hclosed hδ hP hU W' k,
      (∀ (g : H) y, f (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k g (f y)) →
      f ≠ 0 → ∃ φ : W →ₗ[ℂ] W',
        (∀ (g : H) w, φ (W.representation g w) = W'.representation g (φ w)) ∧ φ ≠ 0)
    (hsep' : ∀ f : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
        Complex.Terminal P M U h hclosed hδ hP hU W' k,
      (∀ (g : H) y, f (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k (D.conjugation g) (f y)) →
      f ≠ 0 → ∃ φ : W →ₗ[ℂ] W',
        (∀ (g : H) w, φ (W.representation g w) = W'.representation (D.conjugation g) (φ w)) ∧
          φ ≠ 0)
    (hsimple' : (Complex.terminalRepresentation P M U h hclosed hδ hP hU W' k).IsIrreducible)
    (hadmT : IsAdmissible (Complex.terminalRepresentation P M U h hclosed hδ hP hU B k))
    (e : (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).Equiv
      (terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k)) :
    Nonempty ((extension D F hF A E hE hEE).Equiv (extension D F hF B E' hE' hEE')) := by
  rcases terminalExtension_equiv_or D h hclosed hδ hP hU F hF ha E hE hEE E' hE' hEE' hirr hirr'
    hW hW' j hj j' hj' k hnt hsep hsep' e with hu | hu
  · exact hu
  obtain ⟨u⟩ := hu
  have inj := hom_injective hW' j' hj'
  have hj'0 : SmoothRep.hom j' ≠ 0 := fun h0 => hj' (by
    rw [← SmoothRep.ofHom_hom j', h0]
    rfl)
  by_cases hs : Function.Surjective (SmoothRep.hom j')
  swap
  · -- `B` restricted to `H` has two pieces, so `B` is isomorphic to its twist.
    have hb := D.column_bijective (extension D F hF B E' hE' hEE') hirr' hW'
      (restrictHom D F hF E' hE' hEE' j') (fun h0 => hj'0 (Representation.IntertwiningMap.ext
        (LinearMap.ext fun w => by
          have := congrArg (fun f => f w) h0
          exact this))) hs
    exact ⟨u.trans (D.twistEquiv (extension D F hF B E' hE' hEE')
      (restrictHom D F hF E' hE' hEE' j') hb).symm⟩
  exfalso
  have hi := terminalExtension_comp_isIrreducible D h hclosed hδ hP hU F hF ha E' hE' hEE' hW' j'
    hj' hs k hsimple'
  have hadm : IsAdmissible
      ((terminalExtension D h hclosed hδ hP hU F hF ha B E' hE' hEE' k).comp H.subtype) := by
    rw [terminalExtension, IndexTwo.extend_comp_subtype]
    exact hadmT
  obtain ⟨τe⟩ := terminalExtension_twist_equiv D h hclosed hδ hP hU F hF ha E hE hEE E' hE' hEE' k
    u e
  exact D.not_equiv_twist _ hi hadm τe

end Separation

end Langlands.Aubert.Twisted
