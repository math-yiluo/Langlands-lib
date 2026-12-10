import Langlands.Representation.Archimedean.MinusWedgeCasimirAnnihilation
import Langlands.Representation.Archimedean.DolbeaultCasimirHomotopyStatement

/-!
# The Casimir homotopy on the Dolbeault complex

This file proves `DolbeaultCasimirHomotopyStatement`. See `DolbeaultCasimirHomotopy.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uV' uE uM uN uι

/-! ### Wedge operators -/

section Wedge

variable {L : Type uL} [AddCommGroup L] [Module ℂ L] {M : Type uM} [AddCommGroup M] [Module ℂ M]

/-- If the operators `T(x)` commute with each other, then `ε_T ∘ ε_T = 0`. -/
theorem wedgeOperator_wedgeOperator_of_commute (T : L →ₗ[ℂ] Module.End ℂ M)
    (hT : ∀ x y, T x * T y = T y * T x) {q : ℕ} (g : L [⋀^Fin q]→ₗ[ℂ] M) :
    wedgeOperator T (wedgeOperator T g) = 0 := by
  let f : L →ₗ[ℂ] L →ₗ[ℂ] L [⋀^Fin q]→ₗ[ℂ] M :=
    LinearMap.mk₂ ℂ (fun x y => (T x * T y).compAlternatingMap g)
      (fun x x' y => by ext v; simp [add_mul])
      (fun c x y => by ext v; simp)
      (fun x y y' => by ext v; simp [mul_add])
      (fun c x y => by ext v; simp)
  have hf : wedgeFactor T (wedgeOperator T g) = AlternatingMap.alternatizeUncurryFinLM ∘ₗ f := by
    ext x v
    simp [f, wedgeFactor, wedgeOperator, AlternatingMap.alternatizeUncurryFin_apply, map_sum,
      map_zsmul]
  change AlternatingMap.alternatizeUncurryFin (wedgeFactor T (wedgeOperator T g)) = 0
  rw [hf]
  exact AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    fun x y => by ext v; simp [f, hT x y]

/-- A derivation `D` of the arguments and an operator `F` on the values with
`F T(y) = T(D y) + T(y) F`: if `F ∘ g = D ⋆ g`, then `F ∘ ε_T g = D ⋆ ε_T g`. -/
theorem apply_wedgeOperator_eq_argumentDerivation (T : L →ₗ[ℂ] Module.End ℂ M)
    (D : L →ₗ[ℂ] L) (F : Module.End ℂ M) (hF : ∀ y, F * T y = T (D y) + T y * F) {q : ℕ}
    (g : L [⋀^Fin q]→ₗ[ℂ] M) (hg : ∀ Y, F (g Y) = argumentDerivation D g Y)
    (Y : Fin (q + 1) → L) :
    F (wedgeOperator T g Y) = argumentDerivation D (wedgeOperator T g) Y := by
  rw [argumentDerivation_apply]
  simp only [wedgeOperator_apply, map_sum, map_zsmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_succAbove _ j]
  have hFT : F (T (Y j) (g (Fin.removeNth j Y))) =
      T (D (Y j)) (g (Fin.removeNth j Y)) + T (Y j) (F (g (Fin.removeNth j Y))) := by
    rw [← Module.End.mul_apply, hF, LinearMap.add_apply, Module.End.mul_apply]
  rw [hFT, hg, argumentDerivation_apply, map_sum, smul_add, Finset.smul_sum]
  simp only [Function.update_self, Fin.removeNth_update, Fin.removeNth_update_succAbove,
    Function.update_of_ne (Fin.ne_succAbove j _)]
  rfl

theorem alternatingMap_cons_add {q : ℕ} (g : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) (Y : Fin q → L)
    (x y : L) : g (Fin.cons (x + y) Y) = g (Fin.cons x Y) + g (Fin.cons y Y) :=
  g.toMultilinearMap.cons_add Y x y

theorem alternatingMap_cons_smul {q : ℕ} (g : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) (Y : Fin q → L)
    (t : ℂ) (x : L) : g (Fin.cons (t • x) Y) = t • g (Fin.cons x Y) :=
  g.toMultilinearMap.cons_smul Y t x

end Wedge

/-! ### Tensor identities through bilinear maps -/

/-- Transport of the `K`-invariance of a tensor `Σᵢ aᵢ ⊗ bᵢ` through a bilinear map. -/
theorem sum_bilin_ad_eq {K : Type uK} [Group K] {L : Type uL} [AddCommGroup L] [Module ℂ L]
    (ad : Representation ℂ K L) {ι : Type uι} [Fintype ι] {a b : ι → L}
    (hK : ∀ k : K, ∑ i, ad k (a i) ⊗ₜ[ℂ] ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i)
    {N : Type uN} [AddCommGroup N] [Module ℂ N] (γ : L →ₗ[ℂ] L →ₗ[ℂ] N) (k : K) :
    ∑ i, γ (ad k (a i)) (ad k (b i)) = ∑ i, γ (a i) (b i) := by
  have h := congrArg (TensorProduct.lift γ) (hK k)
  simpa only [map_sum, TensorProduct.lift.tmul] using h

namespace HermitianGrading

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)

/-! ### The projections and `ad 𝔨`, `Ad(K)` and `ad H₀` -/

theorem lie_element_lie_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) (Y : L) :
    ⁅G.element, ⁅X, Y⁆⁆ = ⁅X, ⁅G.element, Y⁆⁆ := by
  rw [leibniz_lie, (G.mem_kAlgebra_iff X).mp hX, zero_lie, zero_add]

theorem projPlus_lie_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) (Y : L) :
    G.projPlus ⁅X, Y⁆ = ⁅X, G.projPlus Y⁆ := by
  simp only [projPlus_apply, G.lie_element_lie_of_mem_kAlgebra hX, lie_smul, lie_add]

theorem projZero_lie_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) (Y : L) :
    G.projZero ⁅X, Y⁆ = ⁅X, G.projZero Y⁆ := by
  simp only [projZero_apply, G.lie_element_lie_of_mem_kAlgebra hX, lie_sub]

theorem projMinus_lie_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) (Y : L) :
    G.projMinus ⁅X, Y⁆ = ⁅X, G.projMinus Y⁆ := by
  simp only [projMinus_apply, G.lie_element_lie_of_mem_kAlgebra hX, lie_smul, lie_sub]

theorem projPlus_ad (k : K) (X : L) : G.projPlus (P.ad k X) = P.ad k (G.projPlus X) := by
  simp only [projPlus_apply, map_smul, map_add, P.ad_lie, G.ad_element]

theorem projMinus_ad (k : K) (X : L) : G.projMinus (P.ad k X) = P.ad k (G.projMinus X) := by
  simp only [projMinus_apply, map_smul, map_sub, P.ad_lie, G.ad_element]

theorem projPlus_lie_element (X : L) : G.projPlus ⁅G.element, X⁆ = (1 : ℂ) • G.projPlus X := by
  rw [projPlus_apply, projPlus_apply, G.lie_lie_lie, add_comm, one_smul]

theorem projZero_lie_element (X : L) : G.projZero ⁅G.element, X⁆ = (0 : ℂ) • G.projZero X := by
  rw [projZero_apply, G.lie_lie_lie, sub_self, zero_smul]

theorem projMinus_lie_element (X : L) :
    G.projMinus ⁅G.element, X⁆ = (-1 : ℂ) • G.projMinus X := by
  rw [projMinus_apply, projMinus_apply, G.lie_lie_lie, neg_one_smul, ← smul_neg, neg_sub]

/-- The projection `pr₀ : 𝔤 → 𝔨`, with values in `𝔨`. -/
def kProj : L →ₗ[ℂ] P.kAlgebra :=
  LinearMap.codRestrict P.kAlgebra.toSubmodule G.projZero G.projZero_mem_kAlgebra

variable {ι : Type uι} [Fintype ι]

omit [Fintype ι] in
theorem kProj_apply_eq_kFamily (c : ι → L) (i : ι) : G.kProj (c i) = G.kFamily c i :=
  rfl

omit [Fintype ι] in
theorem minusProj_apply_eq_minusFamily (c : ι → L) (i : ι) :
    G.minusProj (c i) = G.minusFamily c i :=
  rfl

/-- A component `(p ⊗ p') t` of an `ad H₀`-invariant tensor `t = Σᵢ aᵢ ⊗ bᵢ` vanishes when `p`
and `p'` scale `ad H₀` by `s` and `s'` with `s + s' ≠ 0`. -/
theorem sum_bilin_eq_zero_of_eigen {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    {N : Type uN} [AddCommGroup N] [Module ℂ N] (γ : L →ₗ[ℂ] L →ₗ[ℂ] N) (p p' : L →ₗ[ℂ] L)
    (s s' : ℂ) (hp : ∀ X, p ⁅G.element, X⁆ = s • p X) (hp' : ∀ X, p' ⁅G.element, X⁆ = s' • p' X)
    (hs : s + s' ≠ 0) :
    ∑ i, γ (p (a i)) (p' (b i)) = 0 := by
  have h := sum_bilin_lie_add_eq_zero hinv ((γ.comp p).compl₂ p') G.element
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, hp, hp', map_smul,
    LinearMap.smul_apply] at h
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← add_smul] at h
  exact (smul_eq_zero.mp h).resolve_left hs

omit [Fintype ι] in
@[simp]
theorem coe_minusFamily (c : ι → L) (i : ι) : (G.minusFamily c i : L) = G.projMinus (c i) :=
  rfl

theorem minusProj_projMinus (X : L) : G.minusProj (G.projMinus X) = G.minusProj X :=
  Subtype.ext (G.projMinus_of_mem_minus (G.projMinus_mem_minus X))

omit [Fintype ι] in
theorem minusProj_lie_of_mem_kAlgebra (X : P.kAlgebra) (c : ι → L) (i : ι) :
    G.minusProj ⁅(X : L), c i⁆ = G.minusBracket X (G.minusFamily c i) :=
  Subtype.ext (G.projMinus_lie_of_mem_kAlgebra X.2 (c i))

omit [Fintype ι] in
theorem minusProj_ad (k : K) (c : ι → L) (i : ι) :
    G.minusProj (P.ad k (c i)) = G.minusAd k (G.minusFamily c i) :=
  Subtype.ext (G.projMinus_ad k (c i))

/-! ### The Casimir operator in terms of the grading -/

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {E : Type uE} [AddCommGroup E] [Module ℂ E]

omit [LieAlgebra ℂ L] in
theorem lieHom_bracket_apply' {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X Y : L) (v : V) :
    π ⁅X, Y⁆ v = π X (π Y v) - π Y (π X v) := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply]

/-- `Ω_V w = Σᵢ pr₀(aᵢ) pr₀(bᵢ) w + 2 Σᵢ pr₊(aᵢ) pr₋(bᵢ) w − Z w`. -/
theorem casimirOperator_apply_eq_grading {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i)
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (w : V) :
    casimirOperator a b π w =
      ∑ i, π (G.projZero (a i)) (π (G.projZero (b i)) w) +
        (2 : ℂ) • ∑ i, π (G.projPlus (a i)) (π (G.projMinus (b i)) w) -
          π (G.casimirBracket a b : L) w := by
  let γ : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ (fun u v => π u (π v w))
    (fun u u' v => by simp) (fun t u v => by simp) (fun u v v' => by simp)
    (fun t u v => by simp)
  have hγ : ∀ u v, γ u v = π u (π v w) := fun _ _ => rfl
  have hsplit : ∀ i, γ (a i) (b i) =
      (γ (G.projPlus (a i)) (G.projPlus (b i)) + γ (G.projPlus (a i)) (G.projZero (b i)) +
        γ (G.projZero (a i)) (G.projPlus (b i))) +
      (γ (G.projZero (a i)) (G.projMinus (b i)) + γ (G.projMinus (a i)) (G.projZero (b i)) +
        γ (G.projMinus (a i)) (G.projMinus (b i))) +
      (γ (G.projPlus (a i)) (G.projMinus (b i)) + γ (G.projZero (a i)) (G.projZero (b i)) +
        γ (G.projMinus (a i)) (G.projPlus (b i))) := by
    intro i
    conv_lhs => rw [← G.projPlus_add_projZero_add_projMinus (a i),
      ← G.projPlus_add_projZero_add_projMinus (b i)]
    simp only [map_add, LinearMap.add_apply]
    abel
  have e1 := G.sum_bilin_eq_zero_of_eigen hinv γ _ _ _ _ G.projPlus_lie_element
    G.projPlus_lie_element (by norm_num)
  have e2 := G.sum_bilin_eq_zero_of_eigen hinv γ _ _ _ _ G.projPlus_lie_element
    G.projZero_lie_element (by norm_num)
  have e3 := G.sum_bilin_eq_zero_of_eigen hinv γ _ _ _ _ G.projZero_lie_element
    G.projPlus_lie_element (by norm_num)
  have e4 := G.sum_bilin_eq_zero_of_eigen hinv γ _ _ _ _ G.projZero_lie_element
    G.projMinus_lie_element (by norm_num)
  have e5 := G.sum_bilin_eq_zero_of_eigen hinv γ _ _ _ _ G.projMinus_lie_element
    G.projZero_lie_element (by norm_num)
  have e6 := G.sum_bilin_eq_zero_of_eigen hinv γ _ _ _ _ G.projMinus_lie_element
    G.projMinus_lie_element (by norm_num)
  have hsw : ∑ i, γ (G.projMinus (a i)) (G.projPlus (b i)) =
      ∑ i, γ (G.projMinus (b i)) (G.projPlus (a i)) :=
    sum_bilin_eq_of_tensor_symm hsym ((γ.comp G.projMinus).compl₂ G.projPlus)
  have hZ : π (G.casimirBracket a b : L) w =
      ∑ i, π ⁅G.projPlus (a i), G.projMinus (b i)⁆ w := by
    rw [coe_casimirBracket, map_sum, LinearMap.sum_apply]
  have hcomm : ∑ i, γ (G.projMinus (b i)) (G.projPlus (a i)) =
      ∑ i, π (G.projPlus (a i)) (π (G.projMinus (b i)) w) - π (G.casimirBracket a b : L) w := by
    rw [hZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hγ, lieHom_bracket_apply']
    abel
  have hΩ : casimirOperator a b π w = ∑ i, γ (a i) (b i) := casimirOperator_apply a b π w
  rw [hΩ, Finset.sum_congr rfl fun i _ => hsplit i]
  simp only [Finset.sum_add_distrib, e1, e2, e3, e4, e5, e6, zero_add, add_zero]
  rw [hsw, hcomm]
  simp only [hγ]
  module

/-! ### Membership in the cochains -/

theorem mem_dolbeaultCochains_iff (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K E) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    c ∈ G.dolbeaultCochains ρ π σK σ q ↔
      (∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
        π (X : L) (c Y e) =
          argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e)) ∧
      ∀ (k : K) (Y : Fin q → G.minus) (e : E),
        c (fun j => G.minusAd k (Y j)) (σK k e) = ρ k (c Y e) :=
  Iff.rfl

/-! ### The core identity -/

/-- For a `𝔨`-equivariant alternating map `c`:
`Σᵢ pr₊(aᵢ) pr₋(bᵢ) c(Y)(e) + Σᵢ pr₀(aᵢ) ((ad pr₀(bᵢ)) ⋆ c)(Y)(e)
  = ½ (Ω_V c(Y)(e) − c(Y)((Ω_𝔨 − Z) e))`. -/
theorem casimir_core {a b : ι → L} (hsym : ∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i)
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
      π (X : L) (c Y e) =
        argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    (Y : Fin q → G.minus) (e : E) :
    ∑ i, π (G.projPlus (a i)) (π (G.projMinus (b i)) (c Y e)) +
        ∑ i, π (G.projZero (a i))
          (argumentDerivation (G.minusBracket (G.kFamily b i)) (fun Y' => c Y' e) Y) =
      (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) -
        c Y (UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) e)) := by
  have h2 : ∑ i, π (G.projZero (a i)) (π (G.projZero (b i)) (c Y e)) =
      ∑ i, π (G.projZero (a i))
          (argumentDerivation (G.minusBracket (G.kFamily b i)) (fun Y' => c Y' e) Y) +
        ∑ i, π (G.projZero (a i)) (c Y (σ (G.kFamily b i) e)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add]
    exact congrArg (π (G.projZero (a i))) (hc (G.kFamily b i) Y e)
  have h1 : ∑ i, π (G.projZero (a i))
        (argumentDerivation (G.minusBracket (G.kFamily b i)) (fun Y' => c Y' e) Y) =
      ∑ i, argumentDerivation (G.minusBracket (G.kFamily b i))
          (argumentDerivation (G.minusBracket (G.kFamily a i)) (fun Y' => c Y' e)) Y +
        ∑ i, argumentDerivation (G.minusBracket (G.kFamily b i))
          (fun Y' => c Y' (σ (G.kFamily a i) e)) Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [argumentDerivation_apply, argumentDerivation_apply, argumentDerivation_apply, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hc (G.kFamily a i) _ e
  let γ' : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ
    (fun u v => π (G.projZero v) (c Y (σ (G.kProj u) e)))
    (fun u u' v => by simp) (fun t u v => by simp) (fun u v v' => by simp)
    (fun t u v => by simp)
  have h3 : ∑ i, π (G.projZero (a i)) (c Y (σ (G.kFamily b i) e)) =
      ∑ i, π (G.projZero (b i)) (c Y (σ (G.kFamily a i) e)) :=
    (sum_bilin_eq_of_tensor_symm hsym γ').symm
  have h4 : ∑ i, π (G.projZero (b i)) (c Y (σ (G.kFamily a i) e)) =
      ∑ i, argumentDerivation (G.minusBracket (G.kFamily b i))
          (fun Y' => c Y' (σ (G.kFamily a i) e)) Y +
        ∑ i, c Y (σ (G.kFamily b i) (σ (G.kFamily a i) e)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hc (G.kFamily b i) Y _
  let γ'' : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ
    (fun u v => c Y (σ (G.kProj v) (σ (G.kProj u) e)))
    (fun u u' v => by simp) (fun t u v => by simp) (fun u v v' => by simp)
    (fun t u v => by simp)
  have h5 : ∑ i, c Y (σ (G.kFamily b i) (σ (G.kFamily a i) e)) =
      ∑ i, c Y (σ (G.kFamily a i) (σ (G.kFamily b i) e)) :=
    sum_bilin_eq_of_tensor_symm hsym γ''
  have h6 : ∑ i, argumentDerivation (G.minusBracket (G.kFamily b i))
          (argumentDerivation (G.minusBracket (G.kFamily a i)) (fun Y' => c Y' e)) Y +
        argumentDerivation (G.minusBracket (G.casimirBracket a b)) (fun Y' => c Y' e) Y = 0 :=
    minusWedgeCasimirAnnihilation G hsym hinv q ((LinearMap.applyₗ e).compAlternatingMap c) Y
  have h7 := hc (G.casimirBracket a b) Y e
  have hu : c Y (UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) e) =
      ∑ i, c Y (σ (G.kFamily a i) (σ (G.kFamily b i) e)) - c Y (σ (G.casimirBracket a b) e) := by
    simp only [casimirKPart, kCasimir, map_sub, map_sum, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      Module.End.mul_apply]
  rw [G.casimirOperator_apply_eq_grading hsym hinv π (c Y e), hu]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • h2 + (1 / 2 : ℂ) • h1 -
    (1 / 2 : ℂ) • h3 - (1 / 2 : ℂ) • h4 - (1 / 2 : ℂ) • h5 + (1 / 2 : ℂ) • h7 +
    (1 / 2 : ℂ) • h6

/-! ### The cross terms of `d̄h + hd̄` -/

/-- For `Y_k ∈ 𝔭⁻`: `Σᵢ [Y_k, pr₊(aᵢ)] · c(…, pr₋(bᵢ), …)(e) = Σᵢ pr₀(aᵢ) · c(…, [pr₀(bᵢ), Y_k], …)(e)`,
the slot `k` being replaced. -/
theorem sum_lie_plus_update_eq {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ} (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (Y : Fin q → G.minus) (k : Fin q) (e : E) :
    ∑ i, π ⁅(Y k : L), G.projPlus (a i)⁆ (c (Function.update Y k (G.minusFamily b i)) e) =
      ∑ i, π (G.projZero (a i))
        (c (Function.update Y k (G.minusBracket (G.kFamily b i) (Y k))) e) := by
  classical
  let γ : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ
    (fun u v => π u (c (Function.update Y k (G.minusProj v)) e))
    (fun u u' v => by simp) (fun t u v => by simp)
    (fun u v v' => by simp only [map_add, AlternatingMap.map_update_add, LinearMap.add_apply])
    (fun t u v => by simp only [map_smul, AlternatingMap.map_update_smul, LinearMap.smul_apply])
  have hγ : ∀ u v, γ u v = π u (c (Function.update Y k (G.minusProj v)) e) := fun _ _ => rfl
  have h := G.sum_bilin_lie_projPlus_eq hinv γ (Y k).2
  simp only [hγ, G.minusProj_lie_kFamily, G.minusProj_projMinus] at h
  exact h

/-- `(d̄(hc) + h(d̄c))(Y)(e) = Σᵢ pr₊(aᵢ) pr₋(bᵢ) c(Y)(e) + Σ_k Σᵢ [Y_k, pr₊(aᵢ)] · c(…)(e)`. -/
theorem dolbeault_homotopy_add_apply (a b : ι → L) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) (Y : Fin (q + 1) → G.minus) (e : E) :
    G.dolbeaultDifferential π q (G.dolbeaultHomotopy a b π q c) Y e +
        G.dolbeaultHomotopy a b π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
      ∑ i, π (G.projPlus (a i)) (π (G.projMinus (b i)) (c Y e)) +
        ∑ k, ∑ i, π ⁅(Y k : L), G.projPlus (a i)⁆
          (c (Function.update Y k (G.minusFamily b i)) e) := by
  change wedgeOperator (G.minusPostcomposition π)
      (contractionOperator (G.plusPostcomposition π a) (G.minusFamily b) c) Y e +
    contractionOperator (G.plusPostcomposition π a) (G.minusFamily b)
      (wedgeOperator (G.minusPostcomposition π) c) Y e = _
  rw [wedgeOperator_contractionOperator_apply, contractionOperator_wedgeOperator_apply]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, minusPostcomposition_apply,
    plusPostcomposition, LinearMap.llcomp_apply, coe_minusFamily, lieHom_bracket_apply',
    Finset.sum_sub_distrib]
  abel

theorem dolbeault_homotopy_apply_zero (a b : ι → L) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (c : G.minus [⋀^Fin 0]→ₗ[ℂ] (E →ₗ[ℂ] V)) (Y : Fin 0 → G.minus) (e : E) :
    G.dolbeaultHomotopy a b π 0 (G.dolbeaultDifferential π 0 c) Y e =
      ∑ i, π (G.projPlus (a i)) (π (G.projMinus (b i)) (c Y e)) := by
  change contractionOperator (G.plusPostcomposition π a) (G.minusFamily b)
      (wedgeOperator (G.minusPostcomposition π) c) Y e = _
  rw [contractionOperator_wedgeOperator_apply]
  simp only [LinearMap.sum_apply, minusPostcomposition_apply,
    plusPostcomposition, LinearMap.llcomp_apply, coe_minusFamily, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero]

/-- The terms of `[pr₊(aᵢ) ⊗ pr₋(bᵢ)]` moved by `X ∈ 𝔨` cancel. -/
theorem sum_plus_cons_lie_eq_zero {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ} (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E) :
    ∑ i, π (G.projPlus (a i)) (c (Fin.cons (G.minusBracket X (G.minusFamily b i)) Y) e) +
      ∑ i, π ⁅(X : L), G.projPlus (a i)⁆ (c (Fin.cons (G.minusFamily b i) Y) e) = 0 := by
  let γ : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ
    (fun u v => π (G.projPlus u) (c (Fin.cons (G.minusProj v) Y) e))
    (fun u u' v => by simp) (fun t u v => by simp)
    (fun u v v' => by simp only [map_add, alternatingMap_cons_add, LinearMap.add_apply])
    (fun t u v => by simp only [map_smul, alternatingMap_cons_smul, LinearMap.smul_apply])
  have hγ : ∀ u v, γ u v = π (G.projPlus u) (c (Fin.cons (G.minusProj v) Y) e) :=
    fun _ _ => rfl
  have h := sum_bilin_lie_add_eq_zero hinv γ (X : L)
  simp only [hγ, G.projPlus_lie_of_mem_kAlgebra X.2, G.minusProj_lie_of_mem_kAlgebra,
    Finset.sum_add_distrib] at h
  rw [add_comm]
  exact h

end HermitianGrading

open HermitianGrading in
/-- **The Casimir homotopy on the Dolbeault complex.** -/
theorem dolbeaultCasimirHomotopy : DolbeaultCasimirHomotopyStatement := by
  intro K _ L _ _ P G ι _ a b hsym hinv hK V _ _ ρ π hcov E _ _ σK σ
  classical
  have hv : ∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
      ∀ (Y : Fin (q + 1) → G.minus) (e : E),
        G.dolbeaultDifferential π q (G.dolbeaultHomotopy a b π q c) Y e +
            G.dolbeaultHomotopy a b π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
          (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) -
            c Y (UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) e)) := by
    intro q c hc Y e
    rw [G.dolbeault_homotopy_add_apply a b π c Y e]
    have hkey : ∑ k, ∑ i, π ⁅(Y k : L), G.projPlus (a i)⁆
          (c (Function.update Y k (G.minusFamily b i)) e) =
        ∑ i, π (G.projZero (a i))
          (argumentDerivation (G.minusBracket (G.kFamily b i)) (fun Y' => c Y' e) Y) := by
      simp only [G.sum_lie_plus_update_eq hinv π c Y _ e, argumentDerivation_apply, map_sum]
      exact Finset.sum_comm
    rw [hkey]
    exact G.casimir_core hsym hinv π σ c hc.1 Y e
  have h0 : ∀ c ∈ G.dolbeaultCochains ρ π σK σ 0, ∀ (Y : Fin 0 → G.minus) (e : E),
      G.dolbeaultHomotopy a b π 0 (G.dolbeaultDifferential π 0 c) Y e =
        (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) -
          c Y (UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) e)) := by
    intro c hc Y e
    rw [G.dolbeault_homotopy_apply_zero a b π c Y e]
    have h := G.casimir_core hsym hinv π σ c hc.1 Y e
    simp only [argumentDerivation_apply, Finset.univ_eq_empty, Finset.sum_empty, map_zero,
      Finset.sum_const_zero, add_zero] at h
    exact h
  have hT : ∀ x y : G.minus, G.minusPostcomposition (E := E) π x * G.minusPostcomposition π y =
      G.minusPostcomposition π y * G.minusPostcomposition π x := by
    intro x y
    ext φ e
    simp only [Module.End.mul_apply, minusPostcomposition_apply]
    rw [← sub_eq_zero, ← lieHom_bracket_apply', G.lie_minus_minus x.2 y.2, map_zero,
      LinearMap.zero_apply]
  refine ⟨?_, ?_, ?_, ?_, hv, h0, fun cE hcE => ⟨fun q c hc Y e => ?_, fun c hc Y e => ?_⟩⟩
  · -- `d̄` preserves the cochains
    intro q c hc
    refine ⟨fun X Y e => ?_, fun k Y e => ?_⟩
    · let F : Module.End ℂ (E →ₗ[ℂ] V) :=
        LinearMap.llcomp ℂ E V V (π X) - LinearMap.lcomp ℂ V (σ X)
      have hF : ∀ y, F * G.minusPostcomposition π y =
          G.minusPostcomposition π (G.minusBracket X y) + G.minusPostcomposition π y * F := by
        intro y
        ext φ e
        simp only [F, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.llcomp_apply, LinearMap.lcomp_apply, minusPostcomposition_apply,
          coe_minusBracket_apply, lieHom_bracket_apply', map_sub]
        abel
      have hg : ∀ Y', F (c Y') = argumentDerivation (G.minusBracket X) c Y' := by
        intro Y'
        ext e
        have h := hc.1 X Y' e
        simp only [argumentDerivation_apply] at h
        simp only [F, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
          argumentDerivation_apply, LinearMap.sum_apply, h]
        abel
      have h := LinearMap.congr_fun
        (apply_wedgeOperator_eq_argumentDerivation (G.minusPostcomposition π)
          (G.minusBracket X) F hF c hg Y) e
      simp only [F, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
        argumentDerivation_apply, LinearMap.sum_apply] at h
      change π (X : L) (wedgeOperator (G.minusPostcomposition π) c Y e) =
        argumentDerivation (G.minusBracket X)
          (fun Y' => wedgeOperator (G.minusPostcomposition π) c Y' e) Y +
          wedgeOperator (G.minusPostcomposition π) c Y (σ X e)
      rw [argumentDerivation_apply, ← h]
      abel
    · rw [dolbeaultDifferential_apply, dolbeaultDifferential_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul]
      congr 1
      have hr : Fin.removeNth j (fun j => G.minusAd k (Y j)) =
          fun i => G.minusAd k (Fin.removeNth j Y i) := rfl
      rw [hr, hcov, ← hc.2 k (Fin.removeNth j Y) e, coe_minusAd_apply]
  · -- `d̄ ∘ d̄ = 0`
    intro q c
    exact wedgeOperator_wedgeOperator_of_commute _ hT c
  · -- `h` preserves the cochains
    intro q c hc
    refine ⟨fun X Y e => ?_, fun k Y e => ?_⟩
    · have hz := G.sum_plus_cons_lie_eq_zero hinv π c X Y e
      have hX : ∀ i, π (X : L) (π (G.projPlus (a i)) (c (Fin.cons (G.minusFamily b i) Y) e)) =
          π (G.projPlus (a i)) (c (Fin.cons (G.minusBracket X (G.minusFamily b i)) Y) e) +
            π ⁅(X : L), G.projPlus (a i)⁆ (c (Fin.cons (G.minusFamily b i) Y) e) +
            ∑ l, π (G.projPlus (a i))
              (c (Fin.cons (G.minusFamily b i) (Function.update Y l (G.minusBracket X (Y l)))) e) +
            π (G.projPlus (a i)) (c (Fin.cons (G.minusFamily b i) Y) (σ X e)) := by
        intro i
        have h := hc.1 X (Fin.cons (G.minusFamily b i) Y) e
        rw [argumentDerivation_apply, Fin.sum_univ_succ] at h
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update] at h
        rw [lieHom_bracket_apply', h, map_add, map_add, map_sum]
        abel
      simp only [dolbeaultHomotopy_apply, argumentDerivation_apply, map_sum, hX,
        Finset.sum_add_distrib]
      rw [hz, zero_add, Finset.sum_comm]
    · have hcons : ∀ (U : G.minus) (Y' : Fin q → G.minus),
          (fun j => G.minusAd k ((Fin.cons U Y' : Fin (q + 1) → G.minus) j)) =
            Fin.cons (G.minusAd k U) (fun j => G.minusAd k (Y' j)) := by
        intro U Y'
        funext j
        exact Fin.cases rfl (fun j => rfl) j
      let γ : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ
        (fun u v => π (G.projPlus u)
          (c (Fin.cons (G.minusProj v) (fun j => G.minusAd k (Y j))) (σK k e)))
        (fun u u' v => by simp) (fun t u v => by simp)
        (fun u v v' => by simp only [map_add, alternatingMap_cons_add, LinearMap.add_apply])
        (fun t u v => by
          simp only [map_smul, alternatingMap_cons_smul, LinearMap.smul_apply])
      have hγ : ∀ u v, γ u v = π (G.projPlus u)
          (c (Fin.cons (G.minusProj v) (fun j => G.minusAd k (Y j))) (σK k e)) :=
        fun _ _ => rfl
      have h := sum_bilin_ad_eq P.ad hK γ k
      simp only [hγ, G.projPlus_ad, G.minusProj_ad] at h
      simp only [dolbeaultHomotopy_apply, map_sum, hcov, ← hc.2, hcons]
      exact h.symm
  · -- naturality
    intro V' _ _ π' φ hφ q c
    ext Y e
    simp only [dolbeaultHomotopy_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.llcomp_apply, map_sum, hφ]
  · rw [hv q c hc Y e, hcE, LinearMap.smul_apply, Module.End.one_apply, map_smul]
  · rw [h0 c hc Y e, hcE, LinearMap.smul_apply, Module.End.one_apply, map_smul]

end Langlands.Archimedean
