import Langlands.Stabilization.Geometric.CuspidalReduction
import Langlands.Stabilization.Geometric.EpsilonContribution
import Langlands.Stabilization.Geometric.ParabolicLinearity

/-! # Coefficient expansions on the two global test spaces -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

section

variable {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

/-- Local epsilon and ordinary orbital maps, with the localization of the global basis. -/
structure EpsilonData (s : Finset ι) (J : ∀ i, Submodule ℂ (H i)) (A : Type*) where
  Γ : ι → Type*
  loc : A → ∀ i, Γ i
  a : ∀ v : s, J v →ₗ[ℂ] (Γ v → ℂ)
  b : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ)

namespace EpsilonData

variable [Fintype ι] {s : Finset ι} {J : ∀ i, Submodule ℂ (H i)} {A : Type*}
    (E : EpsilonData s J A) (c : A → ℂ) {T : Type*} [AddCommGroup T] [Module ℂ T]
    {X : ι → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H T} (D : ProductEvaluation p X)

/-- Local comparison and the finite support of each place's weighted contribution. -/
def Matches (f : ∀ i, H i) (d : A → PlaceFactors ι) : Prop :=
  LocalValues s J E.a E.b E.loc f d ∧ PlaceFactors.Finite c d

/-- At any place missing the local domain, the complementary product vanishes. -/
def Allowed (f : ∀ i, H i) : Prop :=
  ∀ v : s, f v ∉ J v → ∃ i, i ≠ v.val ∧ E.b i (f i) = 0

/-- Use only on spans of products satisfying `Allowed`. -/
def transform : T →ₗ[ℂ] ((∀ i, E.Γ i) → ℂ) :=
  D.epsilonExtension s J E.a E.b

def value (t : T) : ℂ := coefficientValue c E.loc (E.transform D t)

def term (x : A) : T →ₗ[ℂ] ℂ := c x • (LinearMap.proj (E.loc x)).comp (E.transform D)

variable {E c} {f : ∀ i, H i} {d : A → PlaceFactors ι}

theorem Matches.value (h : E.Matches c f d) (hf : E.Allowed f) :
    PlaceFactors.contribution c d s = E.value c D (p f) :=
  h.1.contribution D c hf h.2

theorem Matches.finite (h : E.Matches c f d) (hf : E.Allowed f) :
    (Function.support fun x => E.term c D x (p f)).Finite :=
  h.1.support D c hf h.2

variable {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i)

omit [Fintype ι] in
theorem allowed_of_mem (E : EpsilonData s J A) (hf : ∀ i, f i ∈ J i) : E.Allowed f :=
  fun v hn => (hn (hf v)).elim

/-- Only the principal global datum requires unstable local tests. -/
def stableDomain (J : ∀ i, Submodule ℂ (H i)) (principal : Prop) (i : ι) :
    Submodule ℂ (H i) :=
  if principal then J i ⊓ LinearMap.ker (σ i) else J i

omit [Fintype ι] in
theorem allowed_stable {principal : Prop} (E : EpsilonData s (stableDomain σ J principal) A)
    (hb : principal → ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (E.b i))
    (hf : ∀ i, f i ∈ J i) (hu : HasUnstable σ f) : E.Allowed f := by
  intro v hn
  by_cases h : principal
  · rw [stableDomain, ite_eq_left h] at hn
    exact missing_unstable_factor σ (hb h) hf hu v.val hn
  · rw [stableDomain, ite_eq_right h] at hn
    exact (hn (hf v)).elim

end EpsilonData
end

namespace ParabolicTerms

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
    {W : Type s} [Group W] [Fintype W] [MulAction W P.Levi] (M : P.Levi)
    (orders : P.OrbitOrders M W) (h : ∀ t, P.FiniteAt t)
    {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H TV.space} (D : ProductEvaluation p X)
    (C J : ∀ i, Submodule ℂ (H i))

include h in
/-- From the product expansion (2.8) and local comparisons to the coefficient
expansion in the proof of (3.13). -/
theorem sub_par_epsilon {s : Finset V} (E : EpsilonData s J (P.term M).basis.Γ)
    (hs : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → ∃ d,
      E.Matches (P.term M).coefficients.a f d ∧
      P.endoscopicPar (p f) - P.invariantPar (p f) = (orders.relativeOrder : ℂ)⁻¹ *
        PlaceFactors.contribution (P.term M).coefficients.a d s)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J) :
    P.endoscopicPar t - P.invariantPar t = (orders.relativeOrder : ℂ)⁻¹ *
      E.value (P.term M).coefficients.a D t := by
  rw [D.twoPlaceZero_eq C J] at ht
  let R := fun f => AtTwo C f ∧ ∀ i, f i ∈ J i
  let L := E.term (P.term M).coefficients.a D
  have hL : ∀ f, R f → (Function.support fun x => L x (p f)).Finite := by
    rintro f ⟨hf, hj⟩
    obtain ⟨d, hd, _⟩ := hs f hf hj
    exact hd.finite D (E.allowed_of_mem hj)
  have eq : (P.endoscopicParForm h - P.invariantParForm h).domRestrict (products p R) =
      (orders.relativeOrder : ℂ)⁻¹ • productForm L hL := by
    apply ProductEvaluation.ext_products
    rintro f ⟨hf, hj⟩
    obtain ⟨d, hd, he⟩ := hs f hf hj
    change P.endoscopicParForm h (p f) - P.invariantParForm h (p f) =
      (orders.relativeOrder : ℂ)⁻¹ * E.value (P.term M).coefficients.a D (p f)
    rw [endoscopicParForm_apply, invariantParForm_apply, he, hd.value D (E.allowed_of_mem hj)]
  rw [← P.endoscopicParForm_apply h, ← P.invariantParForm_apply h]
  exact DFunLike.congr_fun eq ⟨t, ht⟩

variable {S : V → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : TV.space →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))

include h hq in
/-- Stable expansion on the intersection with the transfer kernel.
Each global datum has its own local arguments and set of contributing places. -/
theorem stablePar_epsilon (principal : (P.term M).Endo → Prop)
    (s : (P.term M).Endo → Finset V)
    (E : ∀ e, EpsilonData (s e) (EpsilonData.stableDomain σ J (principal e))
      ↥((P.term M).endo e).basis.Δ)
    (hb : ∀ e, principal e → ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker ((E e).b i))
    (hs : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → HasUnstable σ f →
      ∃ d : ∀ e, ↥((P.term M).endo e).basis.Δ → PlaceFactors V,
        (∀ e, (E e).Matches (P.stableCoefficient M e) f (d e)) ∧
        P.stablePar (p f) = (orders.relativeOrder : ℂ)⁻¹ * P.auxiliarySum M d s)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J ⊓ LinearMap.ker q) :
    P.stablePar t = (orders.relativeOrder : ℂ)⁻¹ *
      ∑ e, (((P.term M).endo e).iota : ℂ) * (E e).value (P.stableCoefficient M e) D t := by
  rw [D.twoPlaceZero_inf_ker C J σ q hq] at ht
  let R := fun f => AtTwo C f ∧ (∀ i, f i ∈ J i) ∧ HasUnstable σ f
  let L := fun e => (E e).term (P.stableCoefficient M e) D
  have hL : ∀ e f, R f → (Function.support fun x => L e x (p f)).Finite := by
    rintro e f ⟨hf, hj, hu⟩
    obtain ⟨d, hd, _⟩ := hs f hf hj hu
    exact (hd e).finite D ((E e).allowed_stable σ (hb e) hj hu)
  let A := ∑ e, (((P.term M).endo e).iota : ℂ) • productForm (L e) (hL e)
  have hA : ∀ x : products p R, A x =
      ∑ e, (((P.term M).endo e).iota : ℂ) * (E e).value (P.stableCoefficient M e) D x := by
    intro x
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have eq : (P.stableParForm h).domRestrict (products p R) =
      (orders.relativeOrder : ℂ)⁻¹ • A := by
    apply ProductEvaluation.ext_products
    rintro f ⟨hf, hj, hu⟩
    obtain ⟨d, hd, he⟩ := hs f hf hj hu
    rw [LinearMap.smul_apply, hA, smul_eq_mul]
    change P.stableParForm h (p f) = _
    rw [stableParForm_apply, he, auxiliarySum]
    refine congrArg ((orders.relativeOrder : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun e _ => ?_)
    exact congrArg ((((P.term M).endo e).iota : ℂ) * ·)
      ((hd e).value D ((E e).allowed_stable σ (hb e) hj hu))
  have he := DFunLike.congr_fun eq ⟨t, ht⟩
  rw [LinearMap.smul_apply, hA, smul_eq_mul] at he
  rw [← P.stableParForm_apply h]
  exact he

end ParabolicTerms
end Langlands.Stabilization.Geometric
