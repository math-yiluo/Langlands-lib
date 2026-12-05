import Langlands.Covering.GenuineAutomorphicForms
import Langlands.Covering.GenuineConstantTerms

/-!
# Genuine cusp forms on a cover of the adelic general linear group

Let `p : E →* GL_r(𝔸_K)` be a homomorphism from a topological group, `s` a lift of the rational
points and `U` a `UnipotentLiftFamily p s`. A genuine automorphic form is continuous and left
invariant under `s`, so it has constant terms along `U`. It is a cusp form when these constant
terms vanish along every proper block shape. The cusp forms, and the smooth cusp forms, form
subspaces of the genuine automorphic forms and of the smooth genuine automorphic forms.
-/

noncomputable section

universe u v w

open Langlands.Global

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

variable (s) in
/-- The underlying functions of continuous `s`-invariant functions, as a linear map. -/
def rationalInvariantFunctionsCoe : rationalInvariantFunctions s →ₗ[ℂ] (E → ℂ) :=
  (ContinuousMap.coeFnLinearMap ℂ).comp (rationalInvariantFunctions s).subtype

omit [NumberField K] in
theorem rationalInvariantFunctionsCoe_apply (φ : rationalInvariantFunctions s) :
    rationalInvariantFunctionsCoe s φ = ⇑(φ : C(E, ℂ)) :=
  rfl

/-- A continuous `s`-invariant function as an element of `rationalInvariantFunctions s`. -/
def toRationalInvariantFunction {φ : E → ℂ} (hc : Continuous φ) (hφ : IsRationalInvariant s φ) :
    rationalInvariantFunctions s :=
  ⟨⟨φ, hc⟩, hφ⟩

variable {A : Type w} [Group A] (ι : A →* E) (ε : A →* ℂˣ)

/-- A genuine automorphic form as an element of `rationalInvariantFunctions s`. -/
def IsGenuineAutomorphicForm.toRationalInvariant {φ : E → ℂ}
    (H : IsGenuineAutomorphicForm p ι ε s φ) : rationalInvariantFunctions s :=
  toRationalInvariantFunction H.1 H.2.2.1

/-- A smooth genuine automorphic form as an element of `rationalInvariantFunctions s`. -/
def IsSmoothGenuineAutomorphicForm.toRationalInvariant {φ : E → ℂ}
    (H : IsSmoothGenuineAutomorphicForm p ι ε s φ) : rationalInvariantFunctions s :=
  toRationalInvariantFunction H.1 H.2.2.1

variable [ContinuousMul E] [CompactSpace (AdeleQuotient K)] (U : UnipotentLiftFamily p s)

/-- A genuine cusp form: a genuine automorphic form whose constant terms along the lift family
`U` vanish for every proper block shape. -/
def IsGenuineCuspForm (φ : E → ℂ) : Prop :=
  ∃ H : IsGenuineAutomorphicForm p ι ε s φ, IsCuspidal U H.toRationalInvariant

/-- A smooth genuine cusp form: a smooth genuine automorphic form whose constant terms along the
lift family `U` vanish for every proper block shape. -/
def IsSmoothGenuineCuspForm (φ : E → ℂ) : Prop :=
  ∃ H : IsSmoothGenuineAutomorphicForm p ι ε s φ, IsCuspidal U H.toRationalInvariant

/-- The underlying functions of the cuspidal elements of `rationalInvariantFunctions s`. -/
def cuspidalFunctionsImage : Submodule ℂ (E → ℂ) :=
  (cuspidalFunctions U).map (rationalInvariantFunctionsCoe s)

theorem mem_cuspidalFunctionsImage_iff {φ : E → ℂ} (hc : Continuous φ)
    (hφ : IsRationalInvariant s φ) :
    φ ∈ cuspidalFunctionsImage U ↔ IsCuspidal U (toRationalInvariantFunction hc hφ) := by
  constructor
  · rintro ⟨ψ, hψmem, hψ⟩
    have hψ' : ψ = toRationalInvariantFunction hc hφ := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro e
      exact congrFun hψ e
    rw [← hψ']
    exact hψmem
  · intro hcusp
    exact ⟨toRationalInvariantFunction hc hφ, hcusp, rfl⟩

variable (hr : 0 < r) (hp : IsOpenMap p)

/-- The space of genuine cusp forms for the lift family `U`. -/
def genuineCuspForms : Submodule ℂ (E → ℂ) :=
  genuineAutomorphicForms p ι ε s hr hp ⊓ cuspidalFunctionsImage U

/-- The space of smooth genuine cusp forms for the lift family `U`. -/
def smoothGenuineCuspForms : Submodule ℂ (E → ℂ) :=
  smoothGenuineAutomorphicForms p ι ε s hr hp ⊓ cuspidalFunctionsImage U

theorem mem_genuineCuspForms (φ : E → ℂ) :
    φ ∈ genuineCuspForms ι ε U hr hp ↔ IsGenuineCuspForm ι ε U φ := by
  constructor
  · rintro ⟨H, hcusp⟩
    exact ⟨H, (mem_cuspidalFunctionsImage_iff U H.1 H.2.2.1).mp hcusp⟩
  · rintro ⟨H, hcusp⟩
    exact ⟨H, (mem_cuspidalFunctionsImage_iff U H.1 H.2.2.1).mpr hcusp⟩

theorem mem_smoothGenuineCuspForms (φ : E → ℂ) :
    φ ∈ smoothGenuineCuspForms ι ε U hr hp ↔ IsSmoothGenuineCuspForm ι ε U φ := by
  constructor
  · rintro ⟨H, hcusp⟩
    exact ⟨H, (mem_cuspidalFunctionsImage_iff U H.1 H.2.2.1).mp hcusp⟩
  · rintro ⟨H, hcusp⟩
    exact ⟨H, (mem_cuspidalFunctionsImage_iff U H.1 H.2.2.1).mpr hcusp⟩

theorem genuineCuspForms_le : genuineCuspForms ι ε U hr hp ≤ genuineAutomorphicForms p ι ε s hr hp :=
  inf_le_left

theorem smoothGenuineCuspForms_le :
    smoothGenuineCuspForms ι ε U hr hp ≤ smoothGenuineAutomorphicForms p ι ε s hr hp :=
  inf_le_left

/-- The cuspidal functions do not depend on the lift family when the kernel of `p` is central and
killed by a positive integer. -/
theorem cuspidalFunctionsImage_congr (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ}
    (hn : 0 < n) (hker : ∀ x, p x = 1 → x ^ n = 1) (U' : UnipotentLiftFamily p s) :
    cuspidalFunctionsImage U = cuspidalFunctionsImage U' := by
  have hcf : cuspidalFunctions U = cuspidalFunctions U' := by
    ext φ
    constructor
    · intro hφ a b h ha hb
      rw [← constantTerm_congr U h hcent hn hker U']
      exact hφ a b h ha hb
    · intro hφ a b h ha hb
      rw [constantTerm_congr U h hcent hn hker U']
      exact hφ a b h ha hb
  unfold cuspidalFunctionsImage
  rw [hcf]

/-- The genuine cusp forms do not depend on the lift family when the kernel of `p` is central
and killed by a positive integer. -/
theorem genuineCuspForms_congr (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) (U' : UnipotentLiftFamily p s) :
    genuineCuspForms ι ε U hr hp = genuineCuspForms ι ε U' hr hp := by
  unfold genuineCuspForms
  rw [cuspidalFunctionsImage_congr U hcent hn hker U']

/-- The smooth genuine cusp forms do not depend on the lift family when the kernel of `p` is
central and killed by a positive integer. -/
theorem smoothGenuineCuspForms_congr (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ}
    (hn : 0 < n) (hker : ∀ x, p x = 1 → x ^ n = 1) (U' : UnipotentLiftFamily p s) :
    smoothGenuineCuspForms ι ε U hr hp = smoothGenuineCuspForms ι ε U' hr hp := by
  unfold smoothGenuineCuspForms
  rw [cuspidalFunctionsImage_congr U hcent hn hker U']

end Langlands.Covering.GenuineAutomorphic
