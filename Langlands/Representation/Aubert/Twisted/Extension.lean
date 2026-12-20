import Langlands.Representation.Aubert.Twisted.ComplexAction
import Langlands.Representation.Twist.Definitions

/-! Index-two extensions of a group and the extended action on the normalized
induction--Jacquet complex. -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General

universe uI uX uV uW

/-- An index-two subgroup `H` of `X` together with an involution `ε` outside it:
every element of `X` lies in `H` or in the coset `H ε`. -/
structure IndexTwo {X : Type uX} [Group X] (H : Subgroup X) where
  /-- The chosen involution outside `H`. -/
  ε : X
  not_mem : ε ∉ H
  mul_self : ε * ε = 1
  mem_or : ∀ x, x ∈ H ∨ x * ε ∈ H

namespace IndexTwo

variable {X : Type uX} [Group X] {H : Subgroup X} (D : IndexTwo H)

theorem mul_self_assoc (x : X) : D.ε * (D.ε * x) = x := by
  rw [← mul_assoc, D.mul_self, one_mul]

theorem mul_mul_self (x : X) : x * D.ε * D.ε = x := by
  rw [mul_assoc, D.mul_self, mul_one]

theorem mul_mem_of_not_mem {x : X} (hx : x ∉ H) : x * D.ε ∈ H :=
  (D.mem_or x).resolve_left hx

theorem mul_not_mem {x : X} (hx : x ∈ H) : x * D.ε ∉ H := fun hxε =>
  D.not_mem (by simpa using H.mul_mem (H.inv_mem hx) hxε)

theorem conj_mem {x : X} (hx : x ∈ H) : D.ε * x * D.ε ∈ H := by
  rcases D.mem_or (D.ε * x * D.ε) with hc | hc
  · exact hc
  · exfalso
    rw [D.mul_mul_self] at hc
    exact D.not_mem (by simpa using H.mul_mem hc (H.inv_mem hx))

include D in
/-- A product lies in `H` exactly when both or neither factor does. -/
theorem mul_mem_iff (x y : X) : x * y ∈ H ↔ (x ∈ H ↔ y ∈ H) := by
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
  · exact ⟨fun _ => iff_of_true hx hy, fun _ => H.mul_mem hx hy⟩
  · refine ⟨fun hxy => absurd (by simpa using H.mul_mem (H.inv_mem hx) hxy) hy,
      fun hxy => absurd (hxy.mp hx) hy⟩
  · refine ⟨fun hxy => absurd (by simpa using H.mul_mem hxy (H.inv_mem hy)) hx,
      fun hxy => absurd (hxy.mpr hy) hx⟩
  · refine ⟨fun _ => ⟨fun h => absurd h hx, fun h => absurd h hy⟩, fun _ => ?_⟩
    have hxy : x * y = (x * D.ε) * (D.ε * (y * D.ε) * D.ε) := by
      simp only [mul_assoc, D.mul_self_assoc, D.mul_self, mul_one]
    rw [hxy]
    exact H.mul_mem (D.mul_mem_of_not_mem hx) (D.conj_mem (D.mul_mem_of_not_mem hy))

/-- Conjugation by `ε`, an involutive automorphism of `H`. -/
def conjugation : H ≃* H where
  toFun g := ⟨D.ε * g * D.ε, D.conj_mem g.2⟩
  invFun g := ⟨D.ε * g * D.ε, D.conj_mem g.2⟩
  left_inv g := Subtype.ext (by
    show D.ε * (D.ε * (g : X) * D.ε) * D.ε = g
    simp only [mul_assoc, D.mul_self, mul_one, D.mul_self_assoc])
  right_inv g := Subtype.ext (by
    show D.ε * (D.ε * (g : X) * D.ε) * D.ε = g
    simp only [mul_assoc, D.mul_self, mul_one, D.mul_self_assoc])
  map_mul' g g' := Subtype.ext (by
    show D.ε * ((g : X) * g') * D.ε = (D.ε * g * D.ε) * (D.ε * g' * D.ε)
    simp only [mul_assoc, D.mul_self_assoc])

theorem conjugation_apply (g : H) : (D.conjugation g : X) = D.ε * g * D.ε := rfl

theorem conjugation_conjugation (g : H) : D.conjugation (D.conjugation g) = g :=
  D.conjugation.left_inv g

/-- Conjugation by `ε` as an automorphism of the topological group `H`. -/
def continuousConjugation [TopologicalSpace X] [ContinuousMul X] : H ≃ₜ* H :=
  { D.conjugation with
    continuous_toFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    continuous_invFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }

theorem continuousConjugation_apply [TopologicalSpace X] [ContinuousMul X] (g : H) :
    D.continuousConjugation g = D.conjugation g := rfl

open scoped Classical in
/-- The character of `X` trivial on `H` and equal to `-1` off `H`. -/
def character : X →* ℂˣ where
  toFun x := if x ∈ H then 1 else -1
  map_one' := by simp [H.one_mem]
  map_mul' x y := by
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
      simp [D.mul_mem_iff, hx, hy]

theorem character_of_mem {x : X} (hx : x ∈ H) : D.character x = 1 := by
  simp [character, hx]

theorem character_of_not_mem {x : X} (hx : x ∉ H) : D.character x = -1 := by
  simp [character, hx]

section Extend

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ H V) (E : V →ₗ[ℂ] V)

open scoped Classical in
/-- The operator by which `x` acts in the extension: `ρ x` on `H`, and
`ρ (x ε) ∘ E` off `H`. -/
def extendFun (x : X) : V →ₗ[ℂ] V :=
  if hx : x ∈ H then ρ ⟨x, hx⟩ else ρ ⟨x * D.ε, D.mul_mem_of_not_mem hx⟩ ∘ₗ E

theorem extendFun_of_mem {x : X} (hx : x ∈ H) : D.extendFun ρ E x = ρ ⟨x, hx⟩ := by
  simp [extendFun, hx]

theorem extendFun_of_not_mem {x : X} (hx : x ∉ H) :
    D.extendFun ρ E x = ρ ⟨x * D.ε, D.mul_mem_of_not_mem hx⟩ ∘ₗ E := by
  simp [extendFun, hx]

variable (hE : ∀ (g : H) (v : V), E (ρ g v) = ρ (D.conjugation g) (E v))
  (hEE : ∀ v, E (E v) = v)

include hE hEE in
/-- The extension of `ρ` to `X` in which `ε` acts by the involution `E`. -/
def extend : Representation ℂ X V where
  toFun := D.extendFun ρ E
  map_one' := by rw [D.extendFun_of_mem ρ E H.one_mem]; exact map_one ρ
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_apply]
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · rw [D.extendFun_of_mem ρ E (H.mul_mem hx hy), D.extendFun_of_mem ρ E hx,
        D.extendFun_of_mem ρ E hy]
      exact LinearMap.congr_fun (map_mul ρ ⟨x, hx⟩ ⟨y, hy⟩) v
    · have hxy : x * y ∉ H := fun hxy => hy ((D.mul_mem_iff x y).mp hxy |>.mp hx)
      rw [D.extendFun_of_not_mem ρ E hxy, D.extendFun_of_mem ρ E hx,
        D.extendFun_of_not_mem ρ E hy]
      simp only [LinearMap.comp_apply]
      have he : (⟨x * y * D.ε, D.mul_mem_of_not_mem hxy⟩ : H) =
          ⟨x, hx⟩ * ⟨y * D.ε, D.mul_mem_of_not_mem hy⟩ :=
        Subtype.ext (mul_assoc x y D.ε)
      rw [he]
      exact LinearMap.congr_fun (map_mul ρ _ _) _
    · have hxy : x * y ∉ H := fun hxy => hx ((D.mul_mem_iff x y).mp hxy |>.mpr hy)
      rw [D.extendFun_of_not_mem ρ E hxy, D.extendFun_of_not_mem ρ E hx,
        D.extendFun_of_mem ρ E hy]
      simp only [LinearMap.comp_apply]
      rw [hE]
      have he : (⟨x * y * D.ε, D.mul_mem_of_not_mem hxy⟩ : H) =
          ⟨x * D.ε, D.mul_mem_of_not_mem hx⟩ * D.conjugation ⟨y, hy⟩ :=
        Subtype.ext (by
          show x * y * D.ε = x * D.ε * (D.ε * y * D.ε)
          simp only [mul_assoc, D.mul_self_assoc])
      rw [he]
      exact LinearMap.congr_fun (map_mul ρ _ _) _
    · have hxy : x * y ∈ H :=
        (D.mul_mem_iff x y).mpr ⟨fun h => absurd h hx, fun h => absurd h hy⟩
      rw [D.extendFun_of_mem ρ E hxy, D.extendFun_of_not_mem ρ E hx,
        D.extendFun_of_not_mem ρ E hy]
      simp only [LinearMap.comp_apply]
      rw [hE, hEE]
      have he : (⟨x * y, hxy⟩ : H) =
          ⟨x * D.ε, D.mul_mem_of_not_mem hx⟩ *
            D.conjugation ⟨y * D.ε, D.mul_mem_of_not_mem hy⟩ :=
        Subtype.ext (by
          show x * y = x * D.ε * (D.ε * (y * D.ε) * D.ε)
          simp only [mul_assoc, D.mul_self_assoc, D.mul_self, mul_one])
      rw [he]
      exact LinearMap.congr_fun (map_mul ρ _ _) _

theorem extend_apply (x : X) : D.extend ρ E hE hEE x = D.extendFun ρ E x := rfl

theorem extend_apply_of_mem (g : H) (v : V) : D.extend ρ E hE hEE g v = ρ g v := by
  rw [extend_apply, D.extendFun_of_mem ρ E g.2]

theorem extend_comp_subtype : (D.extend ρ E hE hEE).comp H.subtype = ρ := by
  ext g v
  exact D.extend_apply_of_mem ρ E hE hEE g v

theorem extend_epsilon (v : V) : D.extend ρ E hE hEE D.ε v = E v := by
  rw [extend_apply, D.extendFun_of_not_mem ρ E D.not_mem, LinearMap.comp_apply]
  have he : (⟨D.ε * D.ε, D.mul_mem_of_not_mem D.not_mem⟩ : H) = 1 := Subtype.ext D.mul_self
  rw [he, map_one]
  rfl

/-- The extension is smooth when `H` is open and `ρ` is smooth. -/
theorem extend_isSmooth [TopologicalSpace X] (hH : IsOpen (H : Set X)) (hρ : IsSmooth ρ) :
    IsSmooth (D.extend ρ E hE hEE) := by
  intro v
  obtain ⟨K, hK⟩ := hρ v
  refine ⟨⟨K.toSubgroup.map H.subtype, ?_⟩, ?_⟩
  · change IsOpen (Subtype.val '' (K : Set H))
    exact hH.isOpenMap_subtype_val _ K.isOpen
  · rw [fixedVectors, Representation.mem_invariants] at hK ⊢
    rintro ⟨_, k, hk, rfl⟩
    change D.extend ρ E hE hEE (k : X) v = v
    rw [D.extend_apply_of_mem ρ E hE hEE k]
    exact hK ⟨k, hk⟩

/-- Linear maps intertwining the restrictions to `H` and the operators of `ε`
intertwine the extensions. -/
theorem extend_map {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ H W) (E' : W →ₗ[ℂ] W)
    (hE' : ∀ (g : H) (w : W), E' (σ g w) = σ (D.conjugation g) (E' w))
    (hEE' : ∀ w, E' (E' w) = w) (f : V →ₗ[ℂ] W)
    (hf : ∀ (g : H) (v : V), f (ρ g v) = σ g (f v)) (hfE : ∀ v, f (E v) = E' (f v))
    (x : X) (v : V) :
    f (D.extend ρ E hE hEE x v) = D.extend σ E' hE' hEE' x (f v) := by
  rw [extend_apply, extend_apply]
  by_cases hx : x ∈ H
  · rw [D.extendFun_of_mem ρ E hx, D.extendFun_of_mem σ E' hx, hf]
  · rw [D.extendFun_of_not_mem ρ E hx, D.extendFun_of_not_mem σ E' hx, LinearMap.comp_apply,
      LinearMap.comp_apply, hf, hfE]

/-- Replacing the involution `E` by `-E` twists the extension by the quotient
character. -/
theorem extend_neg
    (hE' : ∀ (g : H) (v : V), (-E) (ρ g v) = ρ (D.conjugation g) ((-E) v))
    (hEE' : ∀ v, (-E) ((-E) v) = v) :
    D.extend ρ (-E) hE' hEE' = Langlands.twist D.character (D.extend ρ E hE hEE) := by
  ext x v
  change D.extend ρ (-E) hE' hEE' x v = (D.character x : ℂ) • D.extend ρ E hE hEE x v
  rw [extend_apply, extend_apply]
  by_cases hx : x ∈ H
  · rw [D.extendFun_of_mem ρ (-E) hx, D.extendFun_of_mem ρ E hx, D.character_of_mem hx,
      Units.val_one, one_smul]
  · rw [D.extendFun_of_not_mem ρ (-E) hx, D.extendFun_of_not_mem ρ E hx,
      D.character_of_not_mem hx, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg, Units.val_neg, Units.val_one, neg_one_smul]

end Extend

section Restrict

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ X V)

theorem restrict_epsilon (g : H) (v : V) :
    σ D.ε (σ g v) = σ (D.conjugation g) (σ D.ε v) := by
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
    conjugation_apply]
  congr 2
  simp only [mul_assoc, D.mul_self, mul_one]

theorem epsilon_epsilon (v : V) : σ D.ε (σ D.ε v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, D.mul_self, map_one]
  rfl

/-- A representation of `X` is the extension of its restriction to `H` by the
operator of `ε`. -/
theorem extend_restrict :
    D.extend (σ.comp H.subtype) (σ D.ε) (D.restrict_epsilon σ) (D.epsilon_epsilon σ) = σ := by
  ext x v
  rw [extend_apply]
  by_cases hx : x ∈ H
  · rw [D.extendFun_of_mem _ _ hx]
    rfl
  · rw [D.extendFun_of_not_mem _ _ hx, LinearMap.comp_apply]
    change σ (x * D.ε) (σ D.ε v) = σ x v
    rw [← Module.End.mul_apply, ← map_mul, D.mul_mul_self]

end Restrict

end IndexTwo

/-- If `θ` and `a` are involutions and `S ∘ T = id`, the terminal maps are
mutually inverse. -/
theorem terminalTwist_terminalTwist {ι : Type uI} [Fintype ι] [LinearOrder ι]
    {G : Type uX} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M U : Finset ι → Subgroup G}
    (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
    (hclosed : ∀ s, IsClosed (U s : Set G))
    (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
    (hP : Antitone P) (hU : Monotone U) (F : FamilyTwist P M U)
    (A B : SmoothRep.{0, uX, max uX uV} ℂ G) (T : A →ₗ[ℂ] B)
    (hT : ∀ (g : G) (v : A), T (A.representation g v) = B.representation (F.θ g) (T v))
    (S : B →ₗ[ℂ] A)
    (hS : ∀ (g : G) (v : B), S (B.representation g v) = A.representation (F.θ g) (S v))
    (hθ : ∀ g, F.θ (F.θ g) = g) (ha : Function.Involutive F.a)
    (hST : ∀ v, S (T v) = v) (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    terminalTwist h hclosed hδ hP hU F B A S hS k
        (terminalTwist h hclosed hδ hP hU F A B T hT k y) = y := by
  obtain ⟨x, rfl⟩ := Complex.terminalProjection_surjective P M U h hclosed hδ hP hU A k y
  rw [terminalTwist_projection, terminalTwist_projection,
    degreeTwist_degreeTwist h hclosed hδ hP hU F A B T hT S hS hθ ha hST]

section Complex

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

omit [Fintype ι] [LinearOrder ι] [LocallyCompactSpace H] [NonarchimedeanGroup H] in
include hF in
theorem theta_theta (g : H) : F.θ (F.θ g) = g := by
  rw [hF, hF]
  exact D.conjugation_conjugation g

/-- The action of `X` on the homogeneous degree `k`: `H` acts as before and `ε`
acts by the signed degree map of `E`. -/
def degreeExtension (k : ℕ) : Representation ℂ X (Complex.Degree P M U h hclosed A k) :=
  D.extend (Complex.degreeRepresentation P M U h hclosed A k)
    (degreeTwist h hclosed hδ hP hU F A A E hE k)
    (fun g x => by rw [degreeTwist_representation, hF])
    (fun x => degreeTwist_degreeTwist h hclosed hδ hP hU F A A E hE E hE
      (theta_theta D F hF) ha hEE k x)

/-- The action of `X` on the terminal cokernel of degree `k`. -/
def terminalExtension (k : ℕ) :
    Representation ℂ X (Complex.Terminal P M U h hclosed hδ hP hU A k) :=
  D.extend (Complex.terminalRepresentation P M U h hclosed hδ hP hU A k)
    (terminalTwist h hclosed hδ hP hU F A A E hE k)
    (fun g y => by rw [terminalTwist_representation, hF])
    (fun y => terminalTwist_terminalTwist h hclosed hδ hP hU F A A E hE E hE
      (theta_theta D F hF) ha hEE k y)

omit [Fintype ι] in
theorem degreeExtension_apply_of_mem (k : ℕ) (g : H) (x : Complex.Degree P M U h hclosed A k) :
    degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE k g x =
      Complex.degreeRepresentation P M U h hclosed A k g x :=
  D.extend_apply_of_mem _ _ _ _ g x

omit [Fintype ι] in
theorem degreeExtension_epsilon (k : ℕ) (x : Complex.Degree P M U h hclosed A k) :
    degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE k D.ε x =
      degreeTwist h hclosed hδ hP hU F A A E hE k x :=
  D.extend_epsilon _ _ _ _ x

theorem terminalExtension_apply_of_mem (k : ℕ) (g : H)
    (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k g y =
      Complex.terminalRepresentation P M U h hclosed hδ hP hU A k g y :=
  D.extend_apply_of_mem _ _ _ _ g y

theorem terminalExtension_epsilon (k : ℕ) (y : Complex.Terminal P M U h hclosed hδ hP hU A k) :
    terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k D.ε y =
      terminalTwist h hclosed hδ hP hU F A A E hE k y :=
  D.extend_epsilon _ _ _ _ y

/-- The signed differential is equivariant for the extended actions. -/
def differentialExtension (k : ℕ) :
    (degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).IntertwiningMap
      (degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE (k + 1)) where
  toLinearMap := (Complex.differential P M U h hclosed hδ hP hU A k).toLinearMap
  isIntertwining' x := LinearMap.ext fun v =>
    D.extend_map _ _ _ _ _ _ _ _ _
      (fun g v => Representation.IntertwiningMap.isIntertwining _ _
        (Complex.differential P M U h hclosed hδ hP hU A k) g v)
      (fun v => (degreeTwist_differential h hclosed hδ hP hU F A A E hE k v).symm) x v

/-- The terminal projection is equivariant for the extended actions. -/
def terminalProjectionExtension (k : ℕ) :
    (degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).IntertwiningMap
      (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k) where
  toLinearMap := (Complex.terminalProjection P M U h hclosed hδ hP hU A k).toLinearMap
  isIntertwining' x := LinearMap.ext fun v =>
    D.extend_map _ _ _ _ _ _ _ _ _
      (fun g v => Representation.IntertwiningMap.isIntertwining _ _
        (Complex.terminalProjection P M U h hclosed hδ hP hU A k) g v)
      (fun v => terminalTwist_projection h hclosed hδ hP hU F A A E hE k v) x v

theorem degreeExtension_isSmooth (hH : IsOpen (H : Set X)) (k : ℕ) :
    IsSmooth (degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE k) :=
  D.extend_isSmooth _ _ _ _ hH (Complex.degree_isSmooth P M U h hclosed A k)

theorem terminalExtension_isSmooth (hH : IsOpen (H : Set X)) (k : ℕ) :
    IsSmooth (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k) :=
  D.extend_isSmooth _ _ _ _ hH (Complex.terminal_isSmooth P M U h hclosed hδ hP hU A k)

/-- The terminal cokernel of degree `k` as a smooth representation of `X`. -/
def terminalExtensionObject (hH : IsOpen (H : Set X)) (k : ℕ) :
    SmoothRep.{0, uX, max uI uX uV} ℂ X :=
  SmoothRep.of (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k)
    (terminalExtension_isSmooth D h hclosed hδ hP hU F hF ha A E hE hEE hH k)

section Naturality

variable {A' : SmoothRep.{0, uX, max uX uV} ℂ H} (E' : A' →ₗ[ℂ] A')
  (hE' : ∀ (g : H) (v : A'), E' (A'.representation g v) = A'.representation (F.θ g) (E' v))
  (hEE' : ∀ v, E' (E' v) = v)

/-- A morphism of representations of `H` commuting with the involutions gives an
`X`-equivariant map of degrees. -/
def degreeMapExtension (φ : A ⟶ A') (hφ : ∀ v : A, SmoothRep.hom φ (E v) = E' (SmoothRep.hom φ v))
    (k : ℕ) :
    (degreeExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).IntertwiningMap
      (degreeExtension D h hclosed hδ hP hU F hF ha A' E' hE' hEE' k) where
  toLinearMap := (Complex.degreeMap P M U h hclosed hδ hP hU φ k).toLinearMap
  isIntertwining' x := LinearMap.ext fun v =>
    D.extend_map _ _ _ _ _ _ _ _ _
      (fun g v => Representation.IntertwiningMap.isIntertwining _ _
        (Complex.degreeMap P M U h hclosed hδ hP hU φ k) g v)
      (fun v => degreeMap_degreeTwist h hclosed hδ hP hU F A A E hE E' hE' φ φ hφ k v) x v

/-- A morphism of representations of `H` commuting with the involutions gives an
`X`-equivariant map of terminal cokernels. -/
def terminalMapExtension (φ : A ⟶ A')
    (hφ : ∀ v : A, SmoothRep.hom φ (E v) = E' (SmoothRep.hom φ v)) (k : ℕ) :
    (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE k).IntertwiningMap
      (terminalExtension D h hclosed hδ hP hU F hF ha A' E' hE' hEE' k) where
  toLinearMap := (Complex.terminalMap P M U h hclosed hδ hP hU φ k).toLinearMap
  isIntertwining' x := LinearMap.ext fun v =>
    D.extend_map _ _ _ _ _ _ _ _ _
      (fun g v => Representation.IntertwiningMap.isIntertwining _ _
        (Complex.terminalMap P M U h hclosed hδ hP hU φ k) g v)
      (fun v => terminalMap_terminalTwist h hclosed hδ hP hU F A A E hE E' hE' φ φ hφ k v) x v

end Naturality

end Complex

end Langlands.Aubert.Twisted
