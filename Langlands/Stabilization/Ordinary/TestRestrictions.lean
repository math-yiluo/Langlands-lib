import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! # Test space restrictions in the ordinary trace formula -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.TestRestrictions

section Local

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {Z R : Type*}

/-- Vanishing at every central translate of the unipotent labels in `s`. -/
def unipotentKernel (orb : Z → R → H →ₗ[ℂ] ℂ) (s : Set R) : Submodule ℂ H :=
  ⨅ (z : Z) (r : R) (_ : r ∈ s), LinearMap.ker (orb z r)

/-- The local space with superscript `00`, using all unipotent labels. -/
def localDoubleZero (orb : Z → R → H →ₗ[ℂ] ℂ) : Submodule ℂ H :=
  unipotentKernel orb Set.univ

/-- The local space with superscript `0`, using the parabolic labels. -/
def localZero (orb : Z → R → H →ₗ[ℂ] ℂ) (par : Set R) : Submodule ℂ H :=
  unipotentKernel orb par

theorem mem_unipotentKernel {orb : Z → R → H →ₗ[ℂ] ℂ} {s : Set R} {f : H} :
    f ∈ unipotentKernel orb s ↔ ∀ z r, r ∈ s → orb z r f = 0 := by
  simp only [unipotentKernel, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_localDoubleZero {orb : Z → R → H →ₗ[ℂ] ℂ} {f : H} :
    f ∈ localDoubleZero orb ↔ ∀ z r, orb z r f = 0 := by
  simp [localDoubleZero, mem_unipotentKernel]

theorem localDoubleZero_le (orb : Z → R → H →ₗ[ℂ] ℂ) (par : Set R) :
    localDoubleZero orb ≤ localZero orb par :=
  fun _ hf => mem_unipotentKernel.mpr fun z r _ => mem_localDoubleZero.mp hf z r

variable {L : Type*} {A : L → Type*} [∀ l, AddCommGroup (A l)] [∀ l, Module ℂ (A l)]

/-- Local `M`-cuspidality. `contains l` tests containment of a conjugate of `M` in `l`. -/
def cuspidal (constantTerm : ∀ l, H →ₗ[ℂ] A l) (contains : L → Prop) : Submodule ℂ H :=
  ⨅ (l : L) (_ : ¬ contains l), LinearMap.ker (constantTerm l)

theorem mem_cuspidal {constantTerm : ∀ l, H →ₗ[ℂ] A l} {contains : L → Prop} {f : H} :
    f ∈ cuspidal constantTerm contains ↔ ∀ l, ¬ contains l → constantTerm l f = 0 := by
  simp only [cuspidal, Submodule.mem_iInf, LinearMap.mem_ker]

theorem cuspidal_eq_top (constantTerm : ∀ l, H →ₗ[ℂ] A l) {contains : L → Prop}
    (hall : ∀ l, contains l) : cuspidal constantTerm contains = ⊤ :=
  top_unique fun _ _ => mem_cuspidal.mpr fun l h => False.elim (h (hall l))

end Local

variable {V : Type*} {H : V → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module ℂ (H v)]
  {T : Type*} [AddCommGroup T] [Module ℂ T]

/-- The span of products satisfying a condition on the individual factors. -/
def products (p : MultilinearMap ℂ H T) (P : (∀ v, H v) → Prop) : Submodule ℂ T :=
  Submodule.span ℂ (p '' {f | P f})

theorem product_mem {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {f : ∀ v, H v}
    (h : P f) : p f ∈ products p P := Submodule.subset_span ⟨f, h, rfl⟩

theorem products_le {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {S : Submodule ℂ T} :
    products p P ≤ S ↔ ∀ f, P f → p f ∈ S := by
  rw [products, Submodule.span_le]
  exact ⟨fun h f hf => h ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩

theorem products_mono (p : MultilinearMap ℂ H T) {P Q : (∀ v, H v) → Prop}
    (h : ∀ f, P f → Q f) : products p P ≤ products p Q :=
  products_le.mpr fun f hf => product_mem (h f hf)

/-- Two distinct places of `V` have the local property `C`. -/
def AtTwo (C : ∀ v, Submodule ℂ (H v)) (f : ∀ v, H v) : Prop :=
  ∃ v w, v ≠ w ∧ f v ∈ C v ∧ f w ∈ C w

/-- `H_M` for the local `M`-cuspidal subspaces `C`. -/
def twoPlace (p : MultilinearMap ℂ H T) (C : ∀ v, Submodule ℂ (H v)) : Submodule ℂ T :=
  products p (AtTwo C)

/-- Global superscript `0` with restrictions `K` imposed at `S`. -/
def globalZero (p : MultilinearMap ℂ H T) (S : Set V) (K : ∀ v, Submodule ℂ (H v)) :
    Submodule ℂ T := products p fun f => ∀ v ∈ S, f v ∈ K v

/-- `H_M^0` uses the intersection of two global spaces. -/
def twoPlaceZero (p : MultilinearMap ℂ H T) (C : ∀ v, Submodule ℂ (H v))
    (S : Set V) (K : ∀ v, Submodule ℂ (H v)) : Submodule ℂ T :=
  twoPlace p C ⊓ globalZero p S K

/-- Global superscript `00` inside a specified space `A` with superscript `0`.
At least one place in the finite-place subset `F` satisfies the stronger condition `D`. -/
def globalDoubleZero (p : MultilinearMap ℂ H T) (A : Submodule ℂ T) (F : Set V)
    (D : ∀ v, Submodule ℂ (H v)) : Submodule ℂ T :=
  products p fun f => p f ∈ A ∧ ∃ v ∈ F, f v ∈ D v

theorem globalZero_antitone (p : MultilinearMap ℂ H T) {S S' : Set V} (h : S ⊆ S')
    (K : ∀ v, Submodule ℂ (H v)) : globalZero p S' K ≤ globalZero p S K :=
  products_mono p fun _ hf v hv => hf v (h hv)

theorem globalDoubleZero_le (p : MultilinearMap ℂ H T) (A : Submodule ℂ T) (F : Set V)
    (D : ∀ v, Submodule ℂ (H v)) : globalDoubleZero p A F D ≤ A :=
  products_le.mpr fun _ hf => hf.1

theorem globalDoubleZero_mono (p : MultilinearMap ℂ H T) {A A' : Submodule ℂ T}
    (h : A ≤ A') (F : Set V) (D : ∀ v, Submodule ℂ (H v)) :
    globalDoubleZero p A F D ≤ globalDoubleZero p A' F D :=
  products_mono p fun _ hf => ⟨h hf.1, hf.2⟩

theorem twoPlace_eq_top (p : MultilinearMap ℂ H T) (C : ∀ v, Submodule ℂ (H v))
    (hspan : Submodule.span ℂ (Set.range p) = ⊤)
    {v w : V} (hne : v ≠ w) (hv : C v = ⊤) (hw : C w = ⊤) : twoPlace p C = ⊤ := by
  apply top_unique
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact product_mem (P := AtTwo C) ⟨v, w, hne, by simp [hv], by simp [hw]⟩

/-- A sufficient condition for a pure product to be a restricted test, including an
optional extra global restriction `U` (instability in the quasisplit comparison). -/
theorem mem_restricted {p : MultilinearMap ℂ H T} {C K D : ∀ v, Submodule ℂ (H v)}
    {U : Submodule ℂ T} {S F : Set V} {f : ∀ v, H v} (hC : AtTwo C f)
    (hU : p f ∈ U) (hK : ∀ v ∈ S, f v ∈ K v) (hD : ∃ v ∈ F, f v ∈ D v) :
    p f ∈ globalDoubleZero p (twoPlaceZero p C S K ⊓ U) F D :=
  product_mem (P := fun g => p g ∈ twoPlaceZero p C S K ⊓ U ∧ ∃ v ∈ F, g v ∈ D v)
    ⟨⟨⟨product_mem hC, product_mem (P := fun g => ∀ v ∈ S, g v ∈ K v) hK⟩, hU⟩, hD⟩

end Langlands.Stabilization.Ordinary.TestRestrictions
