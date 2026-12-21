import Langlands.Representation.Aubert.Twisted.Extension
import Langlands.Representation.Category.FiniteIndexRestriction

/-! Sign change of the involution, admissibility through an open subgroup, and the
terminal cokernel of a conjugated representation. -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General

universe uI uX uV

section Negation

variable {ι : Type uI} [LinearOrder ι]
variable {G : Type uX} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable {P M U : Finset ι → Subgroup G}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (F : FamilyTwist P M U)
variable (A B : SmoothRep.{0, uX, max uX uV} ℂ G) (T : A →ₗ[ℂ] B)
  (hT : ∀ (g : G) (v : A), T (A.representation g v) = B.representation (F.θ g) (T v))
  (hT' : ∀ (g : G) (v : A), (-T) (A.representation g v) = B.representation (F.θ g) ((-T) v))

omit [LinearOrder ι] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem valueMap_neg {s t : Finset ι} (hst : s.map F.a.toEmbedding = t)
    (x : Jacquet.Localization.Coinvariants A.representation (U s) 1) :
    valueMap F A B (-T) hT' hst x = -valueMap F A B T hT hst x := by
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation (U s) 1 x
  rw [valueMap_mk, valueMap_mk, LinearMap.neg_apply, map_neg]

omit [LinearOrder ι] in
theorem termTransport_neg {s t : Finset ι} (hst : s.map F.a.toEmbedding = t)
    (f : Complex.Term P M U h hclosed A s) :
    termTransport h hclosed F A B (-T) hT' hst f = -termTransport h hclosed F A B T hT hst f := by
  apply smoothFunctions_ext
  intro x
  rw [termTransport_eval, valueMap_neg F A B T hT hT']
  rfl

theorem degreeTwist_neg (k : ℕ) (x : Complex.Degree P M U h hclosed A k) :
    degreeTwist h hclosed hδ hP hU F A B (-T) hT' k x =
      -degreeTwist h hclosed hδ hP hU F A B T hT k x := by
  funext t
  rw [degreeTwist_apply, termTransport_neg h hclosed F A B T hT hT', smul_neg]
  change _ = -(degreeTwist h hclosed hδ hP hU F A B T hT k x t)
  rw [degreeTwist_apply]

variable [Fintype ι]

/-- Replacing `T` by `-T` changes the sign of the terminal map. -/
theorem terminalTwist_neg (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    terminalTwist h hclosed hδ hP hU F A B (-T) hT' k y =
      -terminalTwist h hclosed hδ hP hU F A B T hT k y := by
  obtain ⟨x, rfl⟩ := Complex.terminalProjection_surjective P M U h hclosed hδ hP hU A k y
  rw [terminalTwist_projection, terminalTwist_projection,
    degreeTwist_neg h hclosed hδ hP hU F A B T hT hT', map_neg]

end Negation

section Admissible

variable {X : Type uX} [Group X] [TopologicalSpace X] {H : Subgroup X}
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A representation whose restriction to an open subgroup is admissible is
admissible. -/
theorem isAdmissible_of_comp_subtype (hH : IsOpen (H : Set X)) (σ : Representation ℂ X V)
    (hσ : IsAdmissible (σ.comp H.subtype)) : IsAdmissible σ := by
  refine ⟨fun v => ?_, fun K => ?_⟩
  · obtain ⟨K, hK⟩ := hσ.1 v
    refine ⟨⟨K.toSubgroup.map H.subtype, ?_⟩, ?_⟩
    · change IsOpen (Subtype.val '' (K : Set H))
      exact hH.isOpenMap_subtype_val _ K.isOpen
    · rw [fixedVectors, Representation.mem_invariants] at hK ⊢
      rintro ⟨_, k, hk, rfl⟩
      exact hK ⟨k, hk⟩
  · let K' : OpenSubgroup H := OpenSubgroup.comap H.subtype continuous_subtype_val K
    have hle : fixedVectors σ K.toSubgroup ≤
        fixedVectors (σ.comp H.subtype) K'.toSubgroup := by
      intro v hv
      rw [fixedVectors, Representation.mem_invariants] at hv ⊢
      rintro ⟨k, hk⟩
      exact hv ⟨(k : X), hk⟩
    have := hσ.2 K'
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

omit [TopologicalSpace X] in
/-- The restriction of an irreducible representation to a normal subgroup of finite
index has an irreducible subrepresentation. -/
theorem exists_isAtom_comp [H.Normal] [H.FiniteIndex] (σ : Representation ℂ X V)
    (hσ : σ.IsIrreducible) : ∃ S : Subrepresentation (σ.comp H.subtype), IsAtom S := by
  obtain ⟨m, W, hW, hsup⟩ := FiniteIndexRestriction.exists_finite_atoms σ H hσ
  cases m with
  | zero =>
    exfalso
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero σ hσ
    have hv' : v ∈ (⨆ i : Fin 0, (W i).toSubmodule) := hsup ▸ Submodule.mem_top
    rw [iSup_of_empty] at hv'
    exact hv ((Submodule.mem_bot ℂ).mp hv')
  | succ m => exact ⟨W 0, hW 0⟩

end Admissible

section Conjugate

variable {ι : Type uI} [Fintype ι] [LinearOrder ι]
variable {G : Type uX} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable {P M U : Finset ι → Subgroup G}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (F : FamilyTwist P M U)
variable (W : SmoothRep.{0, uX, max uX uV} ℂ G)

/-- The representation `W ∘ θ`. -/
def conjugateRep : SmoothRep.{0, uX, max uX uV} ℂ G :=
  SmoothRep.of (W.representation.comp F.θ.toMulEquiv.toMonoidHom)
    (Langlands.isSmooth_comp _ F.θ.continuous W.isSmooth)

omit [Fintype ι] [LinearOrder ι] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem conjugateRep_representation (g : G) (v : W) :
    (conjugateRep F W).representation g v = W.representation (F.θ g) v := rfl

/-- The terminal map of the identity `W ∘ θ → W`, semilinear along `θ`. -/
def conjugateTransport (k : ℕ) :
    Complex.Terminal P M U h hclosed hδ hP hU (conjugateRep F W) k →ₗ[ℂ]
      Complex.Terminal P M U h hclosed hδ hP hU W k :=
  terminalTwist h hclosed hδ hP hU F (conjugateRep F W) W LinearMap.id (fun _ _ => rfl) k

theorem conjugateTransport_representation (k : ℕ) (g : G)
    (y : Complex.Terminal P M U h hclosed hδ hP hU (conjugateRep F W) k) :
    conjugateTransport h hclosed hδ hP hU F W k
        (Complex.terminalRepresentation P M U h hclosed hδ hP hU (conjugateRep F W) k g y) =
      Complex.terminalRepresentation P M U h hclosed hδ hP hU W k (F.θ g)
        (conjugateTransport h hclosed hδ hP hU F W k y) :=
  terminalTwist_representation h hclosed hδ hP hU F (conjugateRep F W) W LinearMap.id
    (fun _ _ => rfl) k g y

omit [Fintype ι] [LinearOrder ι] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem conjugate_id (hθ : ∀ g, F.θ (F.θ g) = g) (g : G) (v : W) :
    (LinearMap.id : W →ₗ[ℂ] conjugateRep F W) (W.representation g v) =
      (conjugateRep F W).representation (F.θ g) ((LinearMap.id : W →ₗ[ℂ] conjugateRep F W) v) := by
  change W.representation g v = W.representation (F.θ (F.θ g)) v
  rw [hθ]

/-- The terminal map of the identity `W → W ∘ θ`. -/
def conjugateTransportInv (hθ : ∀ g, F.θ (F.θ g) = g) (k : ℕ) :
    Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
      Complex.Terminal P M U h hclosed hδ hP hU (conjugateRep F W) k :=
  terminalTwist h hclosed hδ hP hU F W (conjugateRep F W) LinearMap.id (conjugate_id F W hθ) k

theorem conjugateTransport_inv (hθ : ∀ g, F.θ (F.θ g) = g) (ha : Function.Involutive F.a)
    (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU W k) :
    conjugateTransport h hclosed hδ hP hU F W k
      (conjugateTransportInv h hclosed hδ hP hU F W hθ k y) = y :=
  terminalTwist_terminalTwist h hclosed hδ hP hU F W (conjugateRep F W)
    LinearMap.id (conjugate_id F W hθ) LinearMap.id (fun _ _ => rfl) hθ ha (fun _ => rfl) k y

theorem conjugateTransportInv_transport (hθ : ∀ g, F.θ (F.θ g) = g)
    (ha : Function.Involutive F.a) (k : ℕ)
    (y : Complex.Terminal P M U h hclosed hδ hP hU (conjugateRep F W) k) :
    conjugateTransportInv h hclosed hδ hP hU F W hθ k
      (conjugateTransport h hclosed hδ hP hU F W k y) = y :=
  terminalTwist_terminalTwist h hclosed hδ hP hU F (conjugateRep F W) W
    LinearMap.id (fun _ _ => rfl) LinearMap.id (conjugate_id F W hθ) hθ ha (fun _ => rfl) k y

/-- The terminal cokernel of `W ∘ θ` is the terminal cokernel of `W` composed with
`θ`. -/
def conjugateTerminalEquiv (hθ : ∀ g, F.θ (F.θ g) = g) (ha : Function.Involutive F.a)
    (k : ℕ) :
    (Complex.terminalRepresentation P M U h hclosed hδ hP hU (conjugateRep F W) k).Equiv
      ((Complex.terminalRepresentation P M U h hclosed hδ hP hU W k).comp
        F.θ.toMulEquiv.toMonoidHom) :=
  Representation.Equiv.mk
    { toLinearMap := conjugateTransport h hclosed hδ hP hU F W k
      invFun := conjugateTransportInv h hclosed hδ hP hU F W hθ k
      left_inv := conjugateTransportInv_transport h hclosed hδ hP hU F W hθ ha k
      right_inv := conjugateTransport_inv h hclosed hδ hP hU F W hθ ha k }
    fun g => LinearMap.ext fun y =>
      conjugateTransport_representation h hclosed hδ hP hU F W k g y

end Conjugate

section Separation

variable {ι : Type uI} [Fintype ι] [LinearOrder ι]
variable {X : Type uX} [Group X] [TopologicalSpace X] {H : Subgroup X} (D : IndexTwo H)
  [LocallyCompactSpace H] [NonarchimedeanGroup H]
variable {P M U : Finset ι → Subgroup H}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set H))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (F : FamilyTwist P M U)

/-- If the terminal cokernel of an irreducible `W` in degree `k` is irreducible, and
an isomorphism between the terminal cokernels of `W ∘ θ` and `W` comes only from an
isomorphism `W ∘ θ ≅ W`, then a nonzero map `e` of the terminal cokernel with
`e ∘ ρ(g) = ρ(θ g) ∘ e` forces a nonzero map `f` of `W` with the same property. -/
theorem exists_conjugation_of_separation (hF : ∀ g, F.θ g = D.conjugation g)
    (ha : Function.Involutive F.a) (W : SmoothRep.{0, uX, max uX uV} ℂ H)
    (hW : W.IsIrreducible) (k : ℕ)
    (hsimple : (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k).IsIrreducible)
    (hsep : Nonempty
        ((Complex.terminalRepresentation P M U h hclosed hδ hP hU (conjugateRep F W) k).Equiv
          (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k)) →
      Nonempty ((conjugateRep F W).representation.Equiv W.representation))
    (e : Complex.Terminal P M U h hclosed hδ hP hU W k →ₗ[ℂ]
        Complex.Terminal P M U h hclosed hδ hP hU W k)
    (he : ∀ (g : H) y, e (Complex.terminalRepresentation P M U h hclosed hδ hP hU W k g y) =
        Complex.terminalRepresentation P M U h hclosed hδ hP hU W k (D.conjugation g) (e y))
    (hne : e ≠ 0) :
    ∃ f : W →ₗ[ℂ] W,
      (∀ (g : H) w, f (W.representation g w) = W.representation (D.conjugation g) (f w)) ∧
        f ≠ 0 := by
  set ρ := Complex.terminalRepresentation P M U h hclosed hδ hP hU W k
  have hθ : ∀ g, F.θ (F.θ g) = g := theta_theta D F hF
  -- `e` is bijective.
  let S₁ : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker e
      apply_mem_toSubmodule := fun g y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [he, hy, map_zero] }
  let S₂ : Subrepresentation ρ :=
    { toSubmodule := LinearMap.range e
      apply_mem_toSubmodule := by
        rintro g _ ⟨z, rfl⟩
        refine ⟨ρ (D.conjugation g) z, ?_⟩
        rw [he, D.conjugation_conjugation] }
  have inj : Function.Injective e := by
    rcases hsimple.eq_bot_or_eq_top S₁ with h1 | h1
    · apply LinearMap.ker_eq_bot.mp
      change S₁.toSubmodule = ⊥
      rw [h1]
      rfl
    · exfalso
      apply hne
      refine LinearMap.ext fun y => ?_
      have hy : y ∈ S₁.toSubmodule := by
        rw [h1]
        trivial
      exact hy
  have sur : Function.Surjective e := by
    rcases hsimple.eq_bot_or_eq_top S₂ with h2 | h2
    · exfalso
      apply hne
      refine LinearMap.ext fun y => ?_
      have hy : e y ∈ S₂.toSubmodule := ⟨y, rfl⟩
      rw [h2] at hy
      exact (Submodule.mem_bot ℂ).mp hy
    · intro y
      have hy : y ∈ S₂.toSubmodule := by
        rw [h2]
        trivial
      exact hy
  let eE : ρ.Equiv (ρ.comp F.θ.toMulEquiv.toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective e ⟨inj, sur⟩) fun g => LinearMap.ext fun y => by
      change e (ρ g y) = ρ (F.θ g) (e y)
      rw [he, hF]
  obtain ⟨φ⟩ := hsep ⟨(conjugateTerminalEquiv h hclosed hδ hP hU F W hθ ha k).trans eE.symm⟩
  have : Representation.IsIrreducible W.representation := hW
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) W.representation.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine ⟨φ.symm.toLinearEquiv.toLinearMap, fun g v => ?_, fun h0 => ?_⟩
  · have hφ := LinearMap.congr_fun (φ.symm.isIntertwining' g) v
    change φ.symm (W.representation g v) = W.representation (F.θ g) (φ.symm v) at hφ
    change φ.symm (W.representation g v) = W.representation (D.conjugation g) (φ.symm v)
    rw [hφ, hF]
  · apply hw
    apply φ.symm.toLinearEquiv.injective
    rw [map_zero]
    exact LinearMap.congr_fun h0 w

end Separation

section Sign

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
  (hE' : ∀ (g : H) (v : A), (-E) (A.representation g v) = A.representation (F.θ g) ((-E) v))
  (hEE' : ∀ v, (-E) ((-E) v) = v)

/-- Replacing the involution `E` by `-E` twists the action of `X` on the terminal
cokernel by the quotient character. -/
theorem terminalExtension_neg (k : ℕ) :
    terminalExtension D h hclosed hδ hP hU F hF ha A (-E) hE' hEE' k =
      Langlands.twist D.character (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k) := by
  refine MonoidHom.ext fun x => LinearMap.ext fun y => ?_
  change terminalExtension D h hclosed hδ hP hU F hF ha A (-E) hE' hEE' k x y =
    (D.character x : ℂ) • terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k x y
  unfold terminalExtension
  rw [IndexTwo.extend_apply, IndexTwo.extend_apply]
  by_cases hx : x ∈ H
  · rw [D.extendFun_of_mem _ _ hx, D.extendFun_of_mem _ _ hx, D.character_of_mem hx,
      Units.val_one, one_smul]
  · have hc : ((D.character x : ℂˣ) : ℂ) = -1 := by
      rw [D.character_of_not_mem hx, Units.val_neg, Units.val_one]
    rw [D.extendFun_of_not_mem _ _ hx, D.extendFun_of_not_mem _ _ hx, hc,
      LinearMap.comp_apply, LinearMap.comp_apply, neg_one_smul]
    have key := terminalTwist_neg h hclosed hδ hP hU F A A E hE hE' k y
    calc _ = Complex.terminalRepresentation P M U h hclosed hδ hP hU A k
          ⟨x * D.ε, D.mul_mem_of_not_mem hx⟩
          (-terminalTwist h hclosed hδ hP hU F A A E hE k y) := congrArg _ key
      _ = _ := map_neg _ _

end Sign

end Langlands.Aubert.Twisted
