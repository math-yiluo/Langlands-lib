import Langlands.Representation.RealReductive.KoszulCasimirComplex
import Langlands.Representation.RealReductive.EulerPoincareCasimirCommutatorStatement
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-!
# The Casimir relation for the Lefschetz measure: proof

This file proves `Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement`
(`Langlands.RealReductive.eulerPoincareCasimirCommutator`). Let `W` be the Harish-Chandra space of
the finite-dimensional representation `F`, and let `d`, `H` be the Koszul differential and the
Casimir homotopy of `C_c^∞(G) ⊗ W ⊗ Λ 𝔤_ℂ^*`, written as matrices over the operators of
`C_c^∞(G)` (`koszulD`, `koszulH`, with `d H + H d = Ω ⊗ 1 - w`). With the projection
`P = J P_K`, where `P_K` is the `K`-average `∫_K E(k) R_k dk` of the action of `K` (the operator
matrix `kMatrixDensity` of the matrix coefficients `E(k)` of `ρ_F(k) ⊗ Λ(Ad(k)^{-*})`) and
`J = Λ(Q^*)` is the projection onto `Λ 𝔭_ℂ^* ⊆ Λ 𝔤_ℂ^*` (`Q` the projection of `𝔤_ℂ` onto `𝔭_ℂ`
along `𝔨_ℂ`), the grading `Γ = 1 ⊗ γ` and the twist `Θ = θ_W ⊗ Λ(D_ℂ^*)`, the file proves
`P d P = d P`, `P H P = H P`, `Γ d = -(d Γ)`, `Γ P = P Γ`, `Θ² = 1`, `Θ d = σ_*(d) Θ` and
`Θ P = σ_*(P) Θ`; that the entries of `d P` and of `Γ H P Θ` and the supertrace
`τ = ∑ᵢ (Γ P Θ)ᵢᵢ` lie in `R(𝔤, K)`; and that `τ` is the operator of the Lefschetz measure. The
supertrace identity `casimir_supertrace_eq` then writes `Ω τ - w τ` as a sum of twisted
commutators.
-/

noncomputable section

open scoped TensorProduct
open Langlands.CliffordWigner

set_option autoImplicit false

namespace Langlands.CliffordWigner

/-! ## Generic identities -/

section Generic

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {ext : Module.Dual ℂ L →ₗ[ℂ] A} {con : L →ₗ[ℂ] A}

/-- **Naturality of `H`**: if `U β(x) = β'(B x) U` and `U ι(x) = ι(B x) U`, then
`U H_β(a, b) = H_{β'}(B a, B b) U`. -/
theorem mul_hOp (U : A) (β β' : L →ₗ[ℂ] A) (B : L → L) (hβ : ∀ x, U * β x = β' (B x) * U)
    (hcon : ∀ x, U * con x = con (B x) * U) {μ : Type*} [Fintype μ] (a b : μ → L) :
    U * hOp con β a b = hOp con β' (fun l => B (a l)) (fun l => B (b l)) * U := by
  simp only [hOp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, hβ, mul_assoc, hcon, ← mul_assoc]

/-- `ι(x)` anticommutes with `H_β` when `β` commutes with the `ε`'s and `ι`'s. -/
theorem con_mul_hOp (h : IsCAR ext con) {β : L →ₗ[ℂ] A} (hβ : ∀ y, CommutesCAR ext con (β y))
    {μ : Type*} [Fintype μ] (a b : μ → L) (x : L) :
    con x * hOp con β a b = -(hOp con β a b * con x) := by
  simp only [hOp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : con x * con (a l) = -(con (a l) * con x) :=
    eq_neg_of_add_eq_zero_left (h.con_anticomm x (a l))
  rw [← mul_assoc, ← ((hβ (b l)).2 x).eq, mul_assoc, h1, mul_neg, ← mul_assoc]

/-- `d_α` lies in a subalgebra containing the `ε(φ)`, `ι(x)` and `α(x)`. -/
theorem dOp_mem {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ L) (S : Subalgebra ℂ A)
    (hext : ∀ φ, ext φ ∈ S) (hcon : ∀ x, con x ∈ S) (α : L →ₗ[ℂ] A) (hα : ∀ x, α x ∈ S) :
    dOp ext con e α ∈ S := by
  rw [dOp, dLam]
  refine S.add_mem (S.sum_mem fun j _ => S.mul_mem (hα _) (hext _))
    (S.smul_mem (S.sum_mem fun j _ => S.mul_mem (hext _) ?_) _)
  rw [lam_apply]
  exact S.sum_mem fun k _ => S.mul_mem (hext _) (hcon _)

/-- `H_β` lies in a subalgebra containing the `ι(x)` and `β(x)`. -/
theorem hOp_mem (S : Subalgebra ℂ A) (hcon : ∀ x, con x ∈ S) (β : L →ₗ[ℂ] A)
    (hβ : ∀ x, β x ∈ S) {μ : Type*} [Fintype μ] (a b : μ → L) : hOp con β a b ∈ S :=
  S.sum_mem fun _ _ => S.mul_mem (hβ _) (hcon _)

variable {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ L)

omit [Fintype κ] in
/-- Algebra homomorphisms carry `∏ ι(e_z) ε(eᶻ)` to the corresponding product. -/
theorem map_basicProj {A' : Type*} [Ring A'] [Algebra ℂ A'] (f : A →ₐ[ℂ] A') (zs : List κ) :
    f (basicProj ext con e zs) =
      basicProj (f.toLinearMap ∘ₗ ext) (f.toLinearMap ∘ₗ con) e zs := by
  simp only [basicProj, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp

/-- **`d` preserves basic elements**: if `ι(e_z) Y = 0` and `(α + λ)(e_z) Y = 0` for `z ∈ zs`,
then `∏_{z ∈ zs} ι(e_z) ε(eᶻ)` fixes `d_α Y`. -/
theorem basicProj_mul_dOp_mul (h : IsCAR ext con) (α : L →ₗ[ℂ] A)
    (hα : ∀ y, CommutesCAR ext con (α y)) (zs : List κ) (Y : A)
    (hY : ∀ z ∈ zs, con (e z) * Y = 0)
    (hN : ∀ z ∈ zs, (α (e z) + lam ext con e (e z)) * Y = 0) :
    basicProj ext con e zs * (dOp ext con e α * Y) = dOp ext con e α * Y := by
  refine basicProj_mul_of_con_mul e h zs fun z hz => ?_
  have hc := con_mul_dOp_add e h α hα (e z)
  calc con (e z) * (dOp ext con e α * Y)
      = (con (e z) * dOp ext con e α + dOp ext con e α * con (e z)) * Y -
          dOp ext con e α * (con (e z) * Y) := by noncomm_ring
    _ = 0 := by rw [hc, hN z hz, hY z hz, mul_zero, sub_zero]

omit [Fintype κ] in
/-- **`H` preserves basic elements**: if `ι(e_z) Y = 0` for `z ∈ zs`, then
`∏_{z ∈ zs} ι(e_z) ε(eᶻ)` fixes `H_β Y`. -/
theorem basicProj_mul_hOp_mul (h : IsCAR ext con) {β : L →ₗ[ℂ] A}
    (hβ : ∀ y, CommutesCAR ext con (β y)) {μ : Type*} [Fintype μ] (a b : μ → L) (zs : List κ)
    (Y : A) (hY : ∀ z ∈ zs, con (e z) * Y = 0) :
    basicProj ext con e zs * (hOp con β a b * Y) = hOp con β a b * Y := by
  refine basicProj_mul_of_con_mul e h zs fun z hz => ?_
  rw [← mul_assoc, con_mul_hOp h hβ, neg_mul, mul_assoc, hY z hz, mul_zero, neg_zero]

/-- Naturality of a sum of maps. -/
theorem mul_add_apply_of (U : A) (T M : L →ₗ[ℂ] A) (B : L → L)
    (hT : ∀ x, U * T x = T (B x) * U) (hM : ∀ x, U * M x = M (B x) * U) (x : L) :
    U * (T + M) x = (T + M) (B x) * U := by
  rw [LinearMap.add_apply, LinearMap.add_apply, mul_add, add_mul, hT, hM]

/-- Naturality of a difference of maps. -/
theorem mul_sub_apply_of (U : A) (T M : L →ₗ[ℂ] A) (B : L → L)
    (hT : ∀ x, U * T x = T (B x) * U) (hM : ∀ x, U * M x = M (B x) * U) (x : L) :
    U * (T - M) x = (T - M) (B x) * U := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_sub, sub_mul, hT, hM]

/-- `H_β(B(c • y), B y) = ∑ₗ cₗ β(B yₗ) ι(B yₗ)`. -/
theorem hOp_map_smul (β : L →ₗ[ℂ] A) (B : L →ₗ[ℂ] L) {μ : Type*} [Fintype μ] (c : μ → ℂ)
    (y : μ → L) :
    hOp con β (fun l => B (c l • y l)) (fun l => B (y l)) =
      ∑ l, c l • (LinearMap.mul ℂ A).compl₁₂ β con (B (y l)) (B (y l)) := by
  simp only [hOp, map_smul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', mul_smul_comm]

/-- **Naturality of the Koszul differential** `d_{T + M}`. -/
theorem mul_koszulDOp (B : L ≃ₗ[ℂ] L) (hB : ∀ x y, B ⁅x, y⁆ = ⁅B x, B y⁆) (U : A)
    (hext : ∀ φ : Module.Dual ℂ L, U * ext φ = ext (φ ∘ₗ (B.symm : L →ₗ[ℂ] L)) * U)
    (hcon : ∀ x, U * con x = con (B x) * U) (T M : L →ₗ[ℂ] A)
    (hT : ∀ x, U * T x = T (B x) * U) (hM : ∀ x, U * M x = M (B x) * U) :
    U * koszulDOp ext con e T M = koszulDOp ext con e T M * U :=
  mul_dOp e B hB U hext hcon (T + M) (T + M) (mul_add_apply_of U T M B hT hM)

/-- **Naturality of the Casimir homotopy** `H_{T - M}` under a map `B` preserving the tensor
`∑ₗ cₗ yₗ ⊗ yₗ`. -/
theorem mul_koszulHOp (U : A) (T M : L →ₗ[ℂ] A) (B : L →ₗ[ℂ] L)
    (hT : ∀ x, U * T x = T (B x) * U) (hM : ∀ x, U * M x = M (B x) * U)
    (hcon : ∀ x, U * con x = con (B x) * U) {μ : Type*} [Fintype μ] (c : μ → ℂ) (y : μ → L)
    (hinv : ∀ Φ : L →ₗ[ℂ] L →ₗ[ℂ] A,
      ∑ l, c l • Φ (B (y l)) (B (y l)) = ∑ l, c l • Φ (y l) (y l)) :
    U * koszulHOp con T M (fun l => c l • y l) y =
      koszulHOp con T M (fun l => c l • y l) y * U := by
  rw [koszulHOp, mul_hOp U (T - M) (T - M) B (mul_sub_apply_of U T M B hT hM) hcon]
  congr 1
  have h1 := hOp_map_smul (con := con) (T - M) B c y
  have h2 := hOp_map_smul (con := con) (T - M) LinearMap.id c y
  exact h1.trans ((hinv _).trans h2.symm)

omit [Fintype κ] in
/-- **`d_{T + M}` preserves basic elements**: if `ι(e_z) Y = 0` and
`(T + M + λ)(e_z) Y = 0` for `z ∈ zs`, then `∏_{z ∈ zs} ι(e_z) ε(eᶻ)` fixes `d Y`. -/
theorem basicProj_mul_koszulDOp_mul [Fintype κ] (h : IsCAR ext con) (T M : L →ₗ[ℂ] A)
    (hT : ∀ y, CommutesCAR ext con (T y)) (hM : ∀ y, CommutesCAR ext con (M y)) (zs : List κ)
    (Y : A) (hY : ∀ z ∈ zs, con (e z) * Y = 0)
    (hN : ∀ z ∈ zs, (T (e z) + M (e z) + lam ext con e (e z)) * Y = 0) :
    basicProj ext con e zs * (koszulDOp ext con e T M * Y) = koszulDOp ext con e T M * Y :=
  basicProj_mul_dOp_mul e h (T + M)
    (fun y => ⟨fun φ => ((hT y).1 φ).add_left ((hM y).1 φ),
      fun x => ((hT y).2 x).add_left ((hM y).2 x)⟩) zs Y hY hN

omit [Fintype κ] in
/-- **`H_{T - M}` preserves basic elements**: if `ι(e_z) Y = 0` for `z ∈ zs`, then
`∏_{z ∈ zs} ι(e_z) ε(eᶻ)` fixes `H Y`. -/
theorem basicProj_mul_koszulHOp_mul (h : IsCAR ext con) (T M : L →ₗ[ℂ] A)
    (hT : ∀ y, CommutesCAR ext con (T y)) (hM : ∀ y, CommutesCAR ext con (M y))
    {μ : Type*} [Fintype μ] (a b : μ → L) (zs : List κ) (Y : A)
    (hY : ∀ z ∈ zs, con (e z) * Y = 0) :
    basicProj ext con e zs * (koszulHOp con T M a b * Y) = koszulHOp con T M a b * Y :=
  basicProj_mul_hOp_mul e h (β := T - M)
    (fun y => ⟨fun φ => ((hT y).1 φ).sub_left ((hM y).1 φ),
      fun x => ((hT y).2 x).sub_left ((hM y).2 x)⟩) a b zs Y hY

/-- **An odd element anticommutes with the Koszul differential.** -/
theorem mul_koszulDOp_eq_neg (U : A) (hext : ∀ φ, U * ext φ = -(ext φ * U))
    (hcon : ∀ x, U * con x = -(con x * U)) (T M : L →ₗ[ℂ] A) (hT : ∀ x, U * T x = T x * U)
    (hM : ∀ x, U * M x = M x * U) :
    U * koszulDOp ext con e T M = -(koszulDOp ext con e T M * U) :=
  mul_dOp_eq_neg e U hext hcon (T + M) fun x => by
    rw [LinearMap.add_apply, mul_add, add_mul, hT, hM]

/-- **Twisting the Koszul differential**: if `f` fixes the `ε`'s and `ι`'s and
`Θ (T, M)(x) = f((T, M)(B x)) Θ`, then `Θ d = f(d) Θ`. -/
theorem mul_koszulDOp_eq_map (f : A →ₐ[ℂ] A) (hfext : ∀ φ, f (ext φ) = ext φ)
    (hfcon : ∀ x, f (con x) = con x) (B : L ≃ₗ[ℂ] L) (hB : ∀ x y, B ⁅x, y⁆ = ⁅B x, B y⁆)
    (Θ : A) (hext : ∀ φ : Module.Dual ℂ L, Θ * ext φ = ext (φ ∘ₗ (B.symm : L →ₗ[ℂ] L)) * Θ)
    (hcon : ∀ x, Θ * con x = con (B x) * Θ) (T M : L →ₗ[ℂ] A)
    (hT : ∀ x, Θ * T x = f (T (B x)) * Θ) (hM : ∀ x, Θ * M x = f (M (B x)) * Θ) :
    Θ * koszulDOp ext con e T M = f (koszulDOp ext con e T M) * Θ := by
  have h1 : f.toLinearMap ∘ₗ ext = ext := LinearMap.ext hfext
  have h2 : f.toLinearMap ∘ₗ con = con := LinearMap.ext hfcon
  rw [koszulDOp, map_dOp e f, h1, h2]
  refine mul_dOp e B hB Θ hext hcon (T + M) (f.toLinearMap ∘ₗ (T + M)) fun x => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add,
    mul_add, add_mul, hT, hM]

/-- `d_{T + M}` lies in a subalgebra containing the `ε`'s, `ι`'s, `T`'s and `M`'s. -/
theorem koszulDOp_mem (S : Subalgebra ℂ A) (hext : ∀ φ, ext φ ∈ S) (hcon : ∀ x, con x ∈ S)
    (T M : L →ₗ[ℂ] A) (hT : ∀ x, T x ∈ S) (hM : ∀ x, M x ∈ S) : koszulDOp ext con e T M ∈ S :=
  dOp_mem e S hext hcon (T + M) fun x => S.add_mem (hT x) (hM x)

/-- `H_{T - M}` lies in a subalgebra containing the `ι`'s, `T`'s and `M`'s. -/
theorem koszulHOp_mem (S : Subalgebra ℂ A) (hcon : ∀ x, con x ∈ S) (T M : L →ₗ[ℂ] A)
    (hT : ∀ x, T x ∈ S) (hM : ∀ x, M x ∈ S) {μ : Type*} [Fintype μ] (a b : μ → L) :
    koszulHOp con T M a b ∈ S :=
  hOp_mem S hcon (T - M) (fun x => S.sub_mem (hT x) (hM x)) a b

/-- The subalgebra of the elements satisfying a predicate closed under the algebra operations. -/
def subalgebraOf (P : A → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (halg : ∀ c : ℂ, P (algebraMap ℂ A c)) :
    Subalgebra ℂ A where
  carrier := {a | P a}
  mul_mem' {a b} := hmul a b
  add_mem' {a b} := hadd a b
  algebraMap_mem' := halg

/-- `koszulDOp_mem` for a predicate closed under the algebra operations. -/
theorem koszulDOp_mem_of (P : A → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (halg : ∀ c : ℂ, P (algebraMap ℂ A c))
    (hext : ∀ φ, P (ext φ)) (hcon : ∀ x, P (con x)) (T M : L →ₗ[ℂ] A) (hT : ∀ x, P (T x))
    (hM : ∀ x, P (M x)) : P (koszulDOp ext con e T M) :=
  koszulDOp_mem e (subalgebraOf P hadd hmul halg) hext hcon T M hT hM

/-- `koszulHOp_mem` for a predicate closed under the algebra operations. -/
theorem koszulHOp_mem_of (P : A → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (halg : ∀ c : ℂ, P (algebraMap ℂ A c))
    (hcon : ∀ x, P (con x)) (T M : L →ₗ[ℂ] A) (hT : ∀ x, P (T x)) (hM : ∀ x, P (M x))
    {μ : Type*} [Fintype μ] (a b : μ → L) : P (koszulHOp con T M a b) :=
  koszulHOp_mem (subalgebraOf P hadd hmul halg) hcon T M hT hM a b

end Generic

/-- Algebra maps preserve anticommutation. -/
theorem map_mul_eq_neg {A₀ A : Type*} [Ring A₀] [Algebra ℂ A₀] [Ring A] [Algebra ℂ A]
    (f : A₀ →ₐ[ℂ] A) {u v : A₀} (h : u * v = -(v * u)) : f u * f v = -(f v * f u) := by
  rw [← map_mul, h, map_neg, map_mul]

/-- **Image of an odd element.** If `u` anticommutes with all `ε`'s and `ι`'s of `A₀`, then `f u`
anticommutes with the Koszul differential built from their images under `f`. -/
theorem map_mul_koszulDOp_eq_neg {A₀ A : Type*} [Ring A₀] [Algebra ℂ A₀] [Ring A] [Algebra ℂ A]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (f : A₀ →ₐ[ℂ] A) (u : A₀)
    (ext₀ : Module.Dual ℂ L →ₗ[ℂ] A₀) (con₀ : L →ₗ[ℂ] A₀)
    (hext : ∀ φ, u * ext₀ φ = -(ext₀ φ * u)) (hcon : ∀ x, u * con₀ x = -(con₀ x * u))
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ L) (T M : L →ₗ[ℂ] A)
    (hT : ∀ x, f u * T x = T x * f u) (hM : ∀ x, f u * M x = M x * f u) :
    f u * koszulDOp (f.toLinearMap ∘ₗ ext₀) (f.toLinearMap ∘ₗ con₀) e T M =
      -(koszulDOp (f.toLinearMap ∘ₗ ext₀) (f.toLinearMap ∘ₗ con₀) e T M * f u) :=
  mul_koszulDOp_eq_neg e (f u) (fun φ => map_mul_eq_neg f (hext φ))
    (fun x => map_mul_eq_neg f (hcon x)) T M hT hM

/-- With `P = J P_K`: `P (X P) = X P` as soon as `P_K (X J P_K) = X J P_K` and `J` fixes
`X J P_K`. -/
theorem mul_mul_of_basic {A : Type*} [Ring A] {J PK X : A}
    (hX : PK * (X * J * PK) = X * J * PK) (hb : J * (X * (J * PK)) = X * (J * PK)) :
    J * PK * (X * (J * PK)) = X * (J * PK) := by
  rw [mul_assoc J PK, ← mul_assoc X J PK, hX, mul_assoc X J PK, hb]

section Products

variable {A : Type*} [Ring A] {a b c y y' : A}

/-- `a b c y = y' a b c` when `y` commutes with `b`, `c` and `a y = y' a`. -/
theorem mul3_of_left (hb : Commute b y) (hc : Commute c y) (ha : a * y = y' * a) :
    a * b * c * y = y' * (a * b * c) := by
  calc a * b * c * y = a * (b * (c * y)) := by simp only [mul_assoc]
    _ = a * y * (b * c) := by rw [hc.eq, ← mul_assoc b, hb.eq]; simp only [mul_assoc]
    _ = y' * (a * b * c) := by rw [ha]; simp only [mul_assoc]

/-- `a b c y = y' a b c` when `y'` commutes with `a`, `y` with `c`, and `b y = y' b`. -/
theorem mul3_of_mid (ha : Commute a y') (hb : b * y = y' * b) (hc : Commute c y) :
    a * b * c * y = y' * (a * b * c) := by
  calc a * b * c * y = a * (b * y) * c := by rw [mul_assoc _ c, hc.eq]; simp only [mul_assoc]
    _ = a * y' * (b * c) := by rw [hb]; simp only [mul_assoc]
    _ = y' * (a * b * c) := by rw [ha.eq]; simp only [mul_assoc]

/-- `a b c y = y' a b c` when `y'` commutes with `a`, `b` and `c y = y' c`. -/
theorem mul3_of_right (ha : Commute a y') (hb : Commute b y') (hc : c * y = y' * c) :
    a * b * c * y = y' * (a * b * c) := by
  calc a * b * c * y = a * (b * y') * c := by rw [mul_assoc _ c, hc]; simp only [mul_assoc]
    _ = a * y' * (b * c) := by rw [hb.eq]; simp only [mul_assoc]
    _ = y' * (a * b * c) := by rw [ha.eq]; simp only [mul_assoc]

/-- `a b y = y' a b` when `y` commutes with `b` and `a y = y' a`. -/
theorem mul2_of_left (hb : Commute b y) (ha : a * y = y' * a) : a * b * y = y' * (a * b) := by
  rw [mul_assoc, hb.eq, ← mul_assoc, ha, mul_assoc]

/-- `a b y = y' a b` when `y'` commutes with `a` and `b y = y' b`. -/
theorem mul2_of_right (ha : Commute a y') (hb : b * y = y' * b) : a * b * y = y' * (a * b) := by
  rw [mul_assoc, hb, ← mul_assoc, ha.eq, mul_assoc]

/-- `(a + b + c) (J P) = 0` when `(a + (b + c)) P = 0` and `J P = P J`. -/
theorem add_add_mul_mul_eq_zero {J P : A} (h : (a + (b + c)) * P = 0) (hJ : J * P = P * J) :
    (a + b + c) * (J * P) = 0 := by
  rw [hJ, ← mul_assoc, add_assoc, h, zero_mul]

theorem mul_mul_eq_zero_of (h : a * b = 0) : a * (b * c) = 0 := by
  rw [← mul_assoc, h, zero_mul]

theorem mul_mul_comm_of (ha : y * a = a * y) (hb : y * b = b * y) : y * (a * b) = a * b * y := by
  rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

theorem mul_assoc_mul_mul (a b c y' : A) : a * (b * c) * y' = a * b * (c * y') := by
  simp only [mul_assoc]

/-- `y (a b) = a b' y` when `y a = a y` and `y b = b' y`. -/
theorem mul_mul_eq_of {b' : A} (ha : y * a = a * y) (hb : y * b = b' * y) :
    y * (a * b) = a * b' * y := by
  rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

/-- The product of two commuting involutions is an involution. -/
theorem mul_self_eq_one_of (h : Commute a b) (ha : a * a = 1) (hb : b * b = 1) :
    a * b * (a * b) = 1 := by
  rw [mul_assoc, ← mul_assoc b, ← h.eq, mul_assoc, hb, mul_one, ha]

end Products

/-- **Twisted commutators from a trace identity.** Let `S` be a non-unital subalgebra of `A` with
an endomorphism `θ`, and let `τ`, `uᵢⱼ`, `vᵢⱼ` lie in `S`. If
`t τ - w τ = -∑ᵢ ∑ⱼ (θ(uᵢⱼ) vⱼᵢ - vⱼᵢ uᵢⱼ)`, then `t τ` lies in `S` and, as elements of `S`,
`t τ - w τ` is a sum of twisted commutators. -/
theorem exists_twistedCommutator_of_eq {A : Type*} [Ring A] [Algebra ℂ A]
    (S : NonUnitalSubalgebra ℂ A) (θ : S →ₙₐ[ℂ] S) {n : Type*} [Fintype n] (t τ : A) (w : ℂ)
    (u v : n → n → A) (hτ : τ ∈ S) (hu : ∀ i j, u i j ∈ S) (hv : ∀ i j, v i j ∈ S)
    (hm : t * τ - w • τ = -∑ i, ∑ j, ((θ ⟨u i j, hu i j⟩ : A) * v j i - v j i * u i j)) :
    ∃ a b : S, (a : A) = τ ∧ (b : A) = t * (a : A) ∧
      b - w • a ∈ Langlands.twistedCommutatorSubgroup S θ := by
  obtain ⟨c, hc, hcA⟩ : ∃ c : S, c ∈ Langlands.twistedCommutatorSubgroup S θ ∧
      (c : A) = t * τ - w • τ :=
    ⟨-∑ i, ∑ j, (θ ⟨u i j, hu i j⟩ * ⟨v j i, hv j i⟩ - ⟨v j i, hv j i⟩ * ⟨u i j, hu i j⟩),
      neg_mem (sum_mem fun i _ => sum_mem fun j _ => AddSubgroup.subset_closure ⟨_, _, rfl⟩),
      by rw [hm]; push_cast; try rfl⟩
  refine ⟨⟨τ, hτ⟩, w • ⟨τ, hτ⟩ + c, rfl, ?_, ?_⟩
  · push_cast [hcA]
    abel
  · rwa [add_sub_cancel_left]

end Langlands.CliffordWigner

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## The projection of `𝔤_ℂ` onto `𝔭_ℂ` along `𝔨_ℂ` -/

section PProjection

/-- The projection of `𝔤` onto `𝔭` along `𝔨₀` commutes with every linear map preserving `𝔨₀`
and `𝔭`. -/
theorem pProjection_comp_of_mapsTo (A : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hk : ∀ X ∈ R.realKAlgebra, A X ∈ R.realKAlgebra) (hp : ∀ X ∈ R.pSpace, A X ∈ R.pSpace) :
    (R.pSpace.subtype ∘ₗ Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
        R.isCompl_realKAlgebra_pSpace.symm) ∘ₗ A =
      A ∘ₗ (R.pSpace.subtype ∘ₗ Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
        R.isCompl_realKAlgebra_pSpace.symm) := by
  refine LinearMap.ext fun X => ?_
  have hX : X ∈ R.pSpace ⊔ R.realKAlgebra.toSubmodule := by
    rw [R.isCompl_realKAlgebra_pSpace.symm.sup_eq_top]
    trivial
  obtain ⟨p, hp', k, hk', rfl⟩ := Submodule.mem_sup.mp hX
  have hk'' : A k ∈ R.realKAlgebra.toSubmodule := hk k hk'
  have hp'' : A p ∈ R.pSpace := hp p hp'
  simp only [LinearMap.comp_apply, map_add,
    (Submodule.projectionOnto_apply_eq_zero_iff _).mpr hk',
    (Submodule.projectionOnto_apply_eq_zero_iff _).mpr hk'',
    Submodule.projectionOnto_apply_of_mem_left _ hp',
    Submodule.projectionOnto_apply_of_mem_left _ hp'', add_zero, map_zero,
    Submodule.subtype_apply]

/-- The complexified projection `Q` of `𝔤_ℂ` onto `𝔭_ℂ` along `𝔨_ℂ` commutes with the
complexification of every linear map preserving `𝔨₀` and `𝔭`. -/
theorem complexPProjection_comp_baseChange (A : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hk : ∀ X ∈ R.realKAlgebra, A X ∈ R.realKAlgebra) (hp : ∀ X ∈ R.pSpace, A X ∈ R.pSpace) :
    (R.complexPInclusion ∘ₗ R.complexPProjection) ∘ₗ A.baseChange ℂ =
      A.baseChange ℂ ∘ₗ (R.complexPInclusion ∘ₗ R.complexPProjection) := by
  rw [complexPInclusion, complexPProjection, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    R.pProjection_comp_of_mapsTo A hk hp]

theorem complexAdjoint_toLinearMap (g : G) :
    ((R.complexAdjoint g).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) =
      (R.adjoint g : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra).baseChange ℂ := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a X => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `Q` commutes with `Ad(k)`, `k ∈ K`. -/
theorem complexPProjection_comp_complexAdjoint (k : R.maximalCompact) :
    (R.complexPInclusion ∘ₗ R.complexPProjection) ∘ₗ
        ((R.complexAdjoint (k : G)).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _) =
      ((R.complexAdjoint (k : G)).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _) ∘ₗ
        (R.complexPInclusion ∘ₗ R.complexPProjection) := by
  have h : ∀ X, R.adjoint (k : G) X = R.maximalCompactAdjoint k X := fun X => Subtype.ext rfl
  rw [complexAdjoint_toLinearMap]
  refine R.complexPProjection_comp_baseChange _ (fun X hX => ?_) (fun X hX => ?_)
  · change R.adjoint (k : G) X ∈ R.realKAlgebra
    rw [h]
    exact R.maximalCompactAdjoint_mem_realKAlgebra k hX
  · change R.adjoint (k : G) X ∈ R.pSpace
    rw [h]
    exact InfinitesimalBound.maximalCompactAdjoint_mem_pSpace k hX

end PProjection

/-! ## Scalar matrices and the `K`-average -/

section KAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A scalar matrix commuting with every `E(k)` commutes with `P_K`. -/
theorem map_algebraMap_commute_kMatrixDensity (E : R.maximalCompact → Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) (M : Matrix ι ι ℂ) (hM : ∀ k, M * E k = E k * M) :
    M.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) * R.kMatrixDensity E =
      R.kMatrixDensity E * M.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
  rw [R.map_algebraMap_mul_kMatrixDensity M E hE, R.kMatrixDensity_mul_map_algebraMap E hE M]
  simp_rw [hM]

omit [DecidableEq ι] in
theorem continuous_mul_apply {K : Type*} [TopologicalSpace K] {E : K → Matrix ι ι ℂ}
    (hE : ∀ α β, Continuous fun k => E k α β) (M : Matrix ι ι ℂ) (α β : ι) :
    Continuous fun k => (M * E k) α β := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun γ _ => continuous_const.mul (hE γ β)

omit [DecidableEq ι] in
theorem continuous_mul_mul_apply {K : Type*} [TopologicalSpace K] {E : K → Matrix ι ι ℂ}
    (hE : ∀ α β, Continuous fun k => E k α β) (M M' : Matrix ι ι ℂ) (α β : ι) :
    Continuous fun k => (M * E k * M') α β := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun γ _ =>
    (continuous_finsetSum _ fun δ _ => continuous_const.mul (hE δ γ)).mul continuous_const

end KAverage

/-! ## Auxiliary facts -/

section Auxiliary

/-- **A basis of `𝔤_ℂ` adapted to `𝔤 = 𝔨₀ ⊕ 𝔭`**: the vectors indexed by `zs` are `1 ⊗ Z` with
`Z ∈ 𝔨₀`, and the projection `Q` of `𝔤_ℂ` onto `𝔭_ℂ` along `𝔨_ℂ` kills them and fixes the
others. -/
theorem exists_kpBasis : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (zs : List κ),
    (∀ z ∈ zs, ∃ Z ∈ R.realKAlgebra, e z = (1 : ℂ) ⊗ₜ[ℝ] Z) ∧
    ∀ j, (R.complexPInclusion ∘ₗ R.complexPProjection) (e j) = if j ∈ zs then 0 else e j := by
  classical
  let bK := Module.finBasis ℝ R.realKAlgebra.toSubmodule
  let bP := Module.finBasis ℝ R.pSpace
  let b := (bK.prod bP).map (Submodule.prodEquivOfIsCompl _ _ R.isCompl_realKAlgebra_pSpace)
  have hK : ∀ i, b (Sum.inl i) = (bK i : R.lieAlgebra) := fun i => by
    simp [b, Module.Basis.prod_apply]
  have hP : ∀ i, b (Sum.inr i) = (bP i : R.lieAlgebra) := fun i => by
    simp [b, Module.Basis.prod_apply]
  have hproj : ∀ X : R.lieAlgebra,
      (R.complexPInclusion ∘ₗ R.complexPProjection) ((1 : ℂ) ⊗ₜ[ℝ] X) =
        (1 : ℂ) ⊗ₜ[ℝ] (Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
          R.isCompl_realKAlgebra_pSpace.symm X : R.lieAlgebra) := fun X => rfl
  refine ⟨_, inferInstance, inferInstance, b.baseChange ℂ, List.ofFn Sum.inl, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    exact ⟨bK i, (bK i).2, by rw [Module.Basis.baseChange_apply, hK]⟩
  · rintro (i | i)
    · rw [ite_eq_left ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩), Module.Basis.baseChange_apply, hproj, hK,
        (Submodule.projectionOnto_apply_eq_zero_iff _).2 (bK i).2]
      simp
    · have hn : (Sum.inr i : Fin (Module.finrank ℝ R.realKAlgebra.toSubmodule) ⊕ _) ∉
          List.ofFn Sum.inl := by
        rw [List.mem_ofFn']
        rintro ⟨j, hj⟩
        cases hj
      rw [ite_eq_right hn, Module.Basis.baseChange_apply, hproj, hP,
        Submodule.projectionOnto_apply_of_mem_left _ (bP i).2]

/-- `σ_*` is an involution when `σ` is. -/
theorem transport_transport (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (T : Module.End ℂ R.smoothTestFunctions) : σ.transport (σ.transport T) = T := by
  have h2 : ∀ g, σ.toMulEquiv (σ.toMulEquiv g) = g :=
    apply_apply_of_isIdOrInvolutionInverse σ hσ D hD
  have hs : ∀ g, σ.toMulEquiv.symm g = σ.toMulEquiv g := fun g =>
    (MulEquiv.symm_apply_eq _).2 (h2 g).symm
  have hp : ∀ f, σ.pullback (σ.pullback f) = f := fun f =>
    Subtype.ext (funext fun y => congrArg (f : G → ℂ) (h2 y))
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [SmoothKAutomorphism.transport_apply_apply, SmoothKAutomorphism.transport_apply_apply, hp,
    hs, hs, h2]

/-- A matrix with entries in a subalgebra `S` lies in the range of `S ↪ A` on matrices. -/
theorem mem_range_mapMatrix_val {A : Type*} [Semiring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n A} (h : ∀ i j, M i j ∈ S) :
    M ∈ (S.val.mapMatrix (m := n)).range :=
  (AlgHom.mem_range _).2 ⟨fun i j => ⟨M i j, h i j⟩, rfl⟩

theorem apply_mem_of_mem_range_mapMatrix_val {A : Type*} [Semiring A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n A}
    (hM : M ∈ (S.val.mapMatrix (m := n)).range) (i j : n) : M i j ∈ S := by
  obtain ⟨N, rfl⟩ := (AlgHom.mem_range _).1 hM
  exact (N i j).2

/-- Scalar matrices have entries in `U(𝔤_ℂ)`. -/
theorem map_algebraMap_mem_range {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) ∈
      (R.envelopingTestAction.range.val.mapMatrix (m := n)).range :=
  mem_range_mapMatrix_val _ fun i j => Subalgebra.algebraMap_mem _ (M i j)

end Auxiliary


/-! ## The Koszul operators, `K` and the basic projection -/

section Koszul

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ιW ιΛ : Type*} [Fintype ιW] [DecidableEq ιW]
  [Fintype ιΛ] [DecidableEq ιΛ] (bW : Module.Basis ιW ℂ W)
  (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))

local notation "𝕄" => Matrix (ιW × ιΛ) (ιW × ιΛ) (Module.End ℂ R.smoothTestFunctions)

theorem testScalar_map (f : Module.End ℂ W)
    (g : Module.End ℂ (DualExterior R.complexLieAlgebra)) :
    R.testScalar (bW.tensorProduct bΛ) (TensorProduct.map f g) =
      R.koszulModule bW bΛ f * R.koszulExterior bW bΛ g := by
  rw [koszulModule_apply, koszulExterior_apply, ← map_mul]
  exact congrArg _ (LinearMap.rTensor_comp_lTensor (f := f) (g := g)).symm

theorem koszulKMatrix_map_algebraMap (ρ : Representation ℂ R.maximalCompact W)
    (k : R.maximalCompact) :
    (R.koszulKMatrix ρ bW bΛ k).map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) =
      R.koszulModule bW bΛ (ρ k) * R.koszulExterior bW bΛ (R.dualExteriorAdjoint (k : G)) := by
  rw [koszulKMatrix_eq_toMatrix, ← testScalar_apply, testScalar_map]

theorem kMatrixTranslate_koszulKMatrix (ρ : Representation ℂ R.maximalCompact W)
    (k : R.maximalCompact) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k =
      R.koszulModule bW bΛ (ρ k) * R.koszulExterior bW bΛ (R.dualExteriorAdjoint (k : G)) *
        Matrix.diagonal (fun _ => R.rightTranslateTest (k : G)) := by
  rw [kMatrixTranslate_eq, koszulKMatrix_map_algebraMap]

/-- `1 ⊗ f` commutes with every `E(k)` when `f` commutes with the `Λ(Ad(k)^{-*})`. -/
theorem toMatrix_lTensor_mul_koszulKMatrix (ρ : Representation ℂ R.maximalCompact W)
    (f : Module.End ℂ (DualExterior R.complexLieAlgebra))
    (hf : ∀ k : R.maximalCompact,
      f * R.dualExteriorAdjoint (k : G) = R.dualExteriorAdjoint (k : G) * f)
    (k : R.maximalCompact) :
    LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ) (f.lTensor W) *
        R.koszulKMatrix ρ bW bΛ k =
      R.koszulKMatrix ρ bW bΛ k *
        LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ) (f.lTensor W) := by
  have h : f.lTensor W * TensorProduct.map (ρ k) (R.dualExteriorAdjoint (k : G)) =
      TensorProduct.map (ρ k) (R.dualExteriorAdjoint (k : G)) * f.lTensor W := by
    change TensorProduct.map LinearMap.id f * _ = _ * TensorProduct.map LinearMap.id f
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, hf]
    rfl
  rw [koszulKMatrix_eq_toMatrix]
  exact (LinearMap.toMatrix_mul _ _ _).symm.trans
    ((congrArg (LinearMap.toMatrix _ _) h).trans (LinearMap.toMatrix_mul _ _ _))

/-- `1 ⊗ f` commutes with `P_K` when `f` commutes with the `Λ(Ad(k)^{-*})`, `k ∈ K`. -/
theorem koszulExterior_mul_kMatrixDensity (ρ : Representation ℂ R.maximalCompact W)
    (hρ : ∀ α β, Continuous fun k => R.koszulKMatrix ρ bW bΛ k α β)
    (f : Module.End ℂ (DualExterior R.complexLieAlgebra))
    (hf : ∀ k : R.maximalCompact,
      f * R.dualExteriorAdjoint (k : G) = R.dualExteriorAdjoint (k : G) * f) :
    R.koszulExterior bW bΛ f * R.kMatrixDensity (R.koszulKMatrix ρ bW bΛ) =
      R.kMatrixDensity (R.koszulKMatrix ρ bW bΛ) * R.koszulExterior bW bΛ f :=
  R.map_algebraMap_commute_kMatrixDensity _ hρ _
    (R.toMatrix_lTensor_mul_koszulKMatrix bW bΛ ρ f hf)

/-- `Λ(Q^*)` commutes with `Λ(Ad(k)^{-*})`, `k ∈ K`. -/
theorem transposeMap_complexPProjection_mul_dualExteriorAdjoint (k : R.maximalCompact) :
    transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection) * R.dualExteriorAdjoint (k : G) =
      R.dualExteriorAdjoint (k : G) *
        transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection) := by
  rw [dualExteriorAdjoint_eq_transposeMap, transposeMap_comp, transposeMap_comp,
    ← Subgroup.coe_inv, R.complexPProjection_comp_complexAdjoint k⁻¹]

/-- The grade involution commutes with `Λ(Ad(k)^{-*})`. -/
theorem gradeInv_mul_dualExteriorAdjoint (g : G) :
    gradeInv R.complexLieAlgebra * R.dualExteriorAdjoint g =
      R.dualExteriorAdjoint g * gradeInv R.complexLieAlgebra := by
  rw [dualExteriorAdjoint_eq_transposeMap]
  exact gradeInv_mul_map _

theorem commute_diagonal_koszulExterior (t : Module.End ℂ R.smoothTestFunctions)
    (f : Module.End ℂ (DualExterior R.complexLieAlgebra)) :
    Commute (Matrix.diagonal fun _ : ιW × ιΛ => t) (R.koszulExterior bW bΛ f) :=
  commute_diagonal_map_algebraMap t _

theorem commute_diagonal_koszulModule (t : Module.End ℂ R.smoothTestFunctions)
    (f : Module.End ℂ W) :
    Commute (Matrix.diagonal fun _ : ιW × ιΛ => t) (R.koszulModule bW bΛ f) :=
  commute_diagonal_map_algebraMap t _

/-- `ρ(k) π(x) = π(Ad(k) x) ρ(k)` for a `(𝔤_ℂ, K)`-module. -/
theorem rep_mul_of_isGKModule {ρ : Representation ℂ R.maximalCompact W}
    {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W} (hρπ : R.IsGKModule ρ π)
    (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    ρ k * π x = π (R.complexAdjoint (k : G) x) * ρ k := by
  have hx : R.pairAdjoint k x = R.complexAdjoint (k : G) x := by
    induction x using TensorProduct.inductionOn with
    | tmul z X => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine LinearMap.ext fun v => ?_
  have h := hρπ.2.2.2 k x v
  change ρ k (π x v) = π (R.pairAdjoint k x) (ρ k v) at h
  rw [hx] at h
  exact h

/-! ### `K`-equivariance of `d`, `H` and `J` -/

section Equivariance

variable {ρ : Representation ℂ R.maximalCompact W}

/-- `E(k) R_k ε(φ) = ε(φ ∘ Ad(k)⁻¹) E(k) R_k`. -/
theorem kMatrixTranslate_mul_koszulExt (k : R.maximalCompact)
    (φ : Module.Dual ℂ R.complexLieAlgebra) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * R.koszulExt bW bΛ φ =
      R.koszulExt bW bΛ (φ ∘ₗ (((R.complexAdjoint (k : G)).toLinearEquiv.symm :
        R.complexLieAlgebra ≃ₗ[ℂ] R.complexLieAlgebra) : R.complexLieAlgebra →ₗ[ℂ] _)) *
        R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k := by
  rw [kMatrixTranslate_koszulKMatrix]
  refine mul3_of_mid (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _) ?_
    (R.commute_diagonal_koszulExterior bW bΛ _ _)
  rw [koszulExt_apply, koszulExt_apply, ← map_mul, ← map_mul, dualExteriorAdjoint_eq_transposeMap,
    transposeMap_mul_extMul]
  congr 3
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.dualMap_apply, LinearMap.comp_apply]
  congr 1
  change R.complexAdjoint (k : G)⁻¹ x = (R.complexAdjoint (k : G)).symm x
  rw [complexAdjoint_symm_apply]

/-- `E(k) R_k ι(x) = ι(Ad(k) x) E(k) R_k`. -/
theorem kMatrixTranslate_mul_koszulContr (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * R.koszulContr bW bΛ x =
      R.koszulContr bW bΛ (R.complexAdjoint (k : G) x) *
        R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k := by
  rw [kMatrixTranslate_koszulKMatrix]
  refine mul3_of_mid (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _) ?_
    (R.commute_diagonal_koszulExterior bW bΛ _ _)
  have h := transposeMap_mul_contr
    ((R.complexAdjoint (k : G)⁻¹).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _)
    (R.complexAdjoint (k : G) x)
  have hx : ((R.complexAdjoint (k : G)⁻¹).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _)
      (R.complexAdjoint (k : G) x) = x := by
    change R.complexAdjoint (k : G)⁻¹ (R.complexAdjoint (k : G) x) = x
    rw [← complexAdjoint_symm_apply, LieEquiv.symm_apply_apply]
  rw [hx] at h
  rw [koszulContr_apply, koszulContr_apply, ← map_mul, ← map_mul,
    dualExteriorAdjoint_eq_transposeMap, h]

/-- `R_k x = (Ad(k) x) R_k` on the diagonal. -/
theorem diagonal_rightTranslateTest_mul_testDiagonal (g : G) (x : R.complexLieAlgebra) :
    Matrix.diagonal (fun _ : ιW × ιΛ => R.rightTranslateTest g) * R.testDiagonal (ιW × ιΛ) x =
      R.testDiagonal (ιW × ιΛ) (R.complexAdjoint g x) *
        Matrix.diagonal (fun _ : ιW × ιΛ => R.rightTranslateTest g) := by
  rw [testDiagonal_apply, testDiagonal_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, R.rightTranslateTest_mul_envelopingTestAction_ι]

/-- `E(k) R_k (x ⊗ 1) = (Ad(k) x ⊗ 1) E(k) R_k`. -/
theorem kMatrixTranslate_mul_testDiagonal (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * R.testDiagonal (ιW × ιΛ) x =
      R.testDiagonal (ιW × ιΛ) (R.complexAdjoint (k : G) x) *
        R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k := by
  rw [kMatrixTranslate_koszulKMatrix]
  exact mul3_of_right (A := 𝕄) (R.commute_testDiagonal_koszulModule bW bΛ _ _).symm
    (R.commute_testDiagonal_koszulExterior bW bΛ _ _).symm
    (R.diagonal_rightTranslateTest_mul_testDiagonal (k : G) x)

variable {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- `E(k) R_k (1 ⊗ π(x)) = (1 ⊗ π(Ad(k) x)) E(k) R_k` for a `(𝔤_ℂ, K)`-module. -/
theorem kMatrixTranslate_mul_koszulModuleAction (hρπ : R.IsGKModule ρ π) (k : R.maximalCompact)
    (x : R.complexLieAlgebra) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * R.koszulModuleAction bW bΛ π x =
      R.koszulModuleAction bW bΛ π (R.complexAdjoint (k : G) x) *
        R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k := by
  rw [kMatrixTranslate_koszulKMatrix, koszulModuleAction_apply, koszulModuleAction_apply]
  refine mul3_of_left (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _).symm
    (R.commute_diagonal_koszulModule bW bΛ _ _) ?_
  rw [← map_mul, ← map_mul, R.rep_mul_of_isGKModule hρπ]

/-- **`d` is `K`-equivariant**: `E(k) R_k d = d E(k) R_k`. -/
theorem kMatrixTranslate_mul_koszulD (hρπ : R.IsGKModule ρ π) (k : R.maximalCompact)
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * R.koszulD bW bΛ π e =
      R.koszulD bW bΛ π e * R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k :=
  by
  have hext := R.kMatrixTranslate_mul_koszulExt (ρ := ρ) bW bΛ k
  have hcon := R.kMatrixTranslate_mul_koszulContr (ρ := ρ) bW bΛ k
  have hT := R.kMatrixTranslate_mul_testDiagonal (ρ := ρ) bW bΛ k
  have hM := R.kMatrixTranslate_mul_koszulModuleAction bW bΛ hρπ k
  have hB : ∀ x y : R.complexLieAlgebra, (R.complexAdjoint (k : G)).toLinearEquiv ⁅x, y⁆ =
      ⁅(R.complexAdjoint (k : G)).toLinearEquiv x, (R.complexAdjoint (k : G)).toLinearEquiv y⁆ :=
    fun x y => (R.complexAdjoint (k : G)).toLieHom.map_lie x y
  have h0 := mul_koszulDOp (A := 𝕄) (ext := R.koszulExt bW bΛ) (con := R.koszulContr bW bΛ) e
  have h1 := h0 (R.complexAdjoint (k : G)).toLinearEquiv
  have h2 := h1 hB
  have h3 := h2 _ hext
  have h4 := h3 hcon _ _ hT hM
  exact h4

/-- **`H` is `K`-equivariant**: `E(k) R_k H = H E(k) R_k`, by the `Ad(G)`-invariance of the
Casimir tensor. -/
theorem kMatrixTranslate_mul_koszulH (hρπ : R.IsGKModule ρ π) (k : R.maximalCompact)
    {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ}
    (hY : B.IsAdaptedBasis Y s') :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * R.koszulH bW bΛ π Y s' =
      R.koszulH bW bΛ π Y s' * R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k :=
  by
  have hT := R.kMatrixTranslate_mul_testDiagonal (ρ := ρ) bW bΛ k
  have hM := R.kMatrixTranslate_mul_koszulModuleAction bW bΛ hρπ k
  have hcon := R.kMatrixTranslate_mul_koszulContr (ρ := ρ) bW bΛ k
  have hinv := fun Φ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra →ₗ[ℂ] 𝕄 =>
    hY.sum_smul_bilin_complexAdjoint (P := 𝕄) (k : G) Φ
  have h := mul_koszulHOp (A := 𝕄) (con := R.koszulContr bW bΛ)
    (R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k) (R.testDiagonal (ιW × ιΛ))
    (R.koszulModuleAction bW bΛ π)
    ((R.complexAdjoint (k : G)).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] _) hT hM hcon
    (fun a => (s' a : ℂ)) (fun a => (1 : ℂ) ⊗ₜ[ℝ] Y a) hinv
  exact h

end Equivariance

/-! ### The basic projection `J = Λ(Q^*)`, the grading `Γ` and `P = J P_K` -/

section Projection

variable {ρ : Representation ℂ R.maximalCompact W} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}

local notation "𝒥" =>
  R.koszulExterior bW bΛ (transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection))
local notation "𝒫" => R.kMatrixDensity (R.koszulKMatrix ρ bW bΛ)

/-- `J = Λ(Q^*)` commutes with `E(k) R_k`. -/
theorem kMatrixTranslate_mul_koszulExterior_transposeMap (k : R.maximalCompact) :
    R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k * 𝒥 = 𝒥 * R.kMatrixTranslate (R.koszulKMatrix ρ bW bΛ) k := by
  rw [kMatrixTranslate_koszulKMatrix]
  refine mul3_of_mid (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _) ?_
    (R.commute_diagonal_koszulExterior bW bΛ _ _)
  rw [← map_mul, ← map_mul, R.transposeMap_complexPProjection_mul_dualExteriorAdjoint k]

/-- `J P_K = P_K J`. -/
theorem koszulExterior_transposeMap_mul_kMatrixDensity (hρπ : R.IsGKModule ρ π) : 𝒥 * 𝒫 = 𝒫 * 𝒥 :=
  R.koszulExterior_mul_kMatrixDensity bW bΛ ρ
    (R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ) _
    (R.transposeMap_complexPProjection_mul_dualExteriorAdjoint)

/-- `J` in the form `∏_{z ∈ zs} ι(e_z) ε(eᶻ)`. -/
theorem basicProj_koszul_eq {κ : Type*} [DecidableEq κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (zs : List κ)
    (hQ : ∀ j, (R.complexPInclusion ∘ₗ R.complexPProjection) (e j) = if j ∈ zs then 0 else e j) :
    basicProj (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) e zs = 𝒥 := by
  have h := map_basicProj (A := Module.End ℂ (DualExterior R.complexLieAlgebra)) (A' := 𝕄)
    (ext := extMul R.complexLieAlgebra) (con := contr R.complexLieAlgebra) e
    (R.koszulExterior bW bΛ) zs
  rw [← basicProj_eq_transposeMap e zs _ hQ, h]
  rfl

/-- `ι(e_z) J = 0` for `z ∈ zs`. -/
theorem koszulContr_mul_koszulExterior_transposeMap {κ : Type*} [DecidableEq κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (zs : List κ)
    (hQ : ∀ j, (R.complexPInclusion ∘ₗ R.complexPProjection) (e j) = if j ∈ zs then 0 else e j)
    {z : κ} (hz : z ∈ zs) : R.koszulContr bW bΛ (e z) * 𝒥 = 0 := by
  rw [koszulContr_apply, ← map_mul, ← basicProj_eq_transposeMap e zs _ hQ,
    contr_mul_basicProj e zs hz, map_zero]

/-- **Infinitesimal `K`-invariance**: `(Z ⊗ 1 + 1 ⊗ π(Z) + λ(Z)) P_K = 0` for `Z ∈ 𝔨₀`. -/
theorem koszul_add_lam_mul_kMatrixDensity (hρπ : R.IsGKModule ρ π) {Z : R.lieAlgebra}
    (hZ : Z ∈ R.realKAlgebra) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) :
    (R.testDiagonal (ιW × ιΛ) ((1 : ℂ) ⊗ₜ[ℝ] Z) +
        (R.koszulModuleAction bW bΛ π ((1 : ℂ) ⊗ₜ[ℝ] Z) +
          lam (L := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) e
            ((1 : ℂ) ⊗ₜ[ℝ] Z))) * 𝒫 = 0 := by
  have h := R.envelopingTestAction_add_mul_kMatrixDensity (R.koszulKMatrix ρ bW bΛ)
    (R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ) Z
    (fun t => (R.maximalCompactOneParameter hZ t).2) _
    (R.hasDerivAt_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ hZ e)
  have hE : (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (LinearMap.rTensor _ (π ((1 : ℂ) ⊗ₜ[ℝ] Z)) + LinearMap.lTensor W
          (lam (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra) e
            ((1 : ℂ) ⊗ₜ[ℝ] Z)))).map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) =
      R.koszulModuleAction bW bΛ π ((1 : ℂ) ⊗ₜ[ℝ] Z) +
        lam (L := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) e
          ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
    rw [← testScalar_apply, map_add, lam_koszul]
    rfl
  rw [hE, ← testDiagonal_apply] at h
  exact h

/-- **`P d P = d P`** for `P = J P_K`. -/
theorem basic_mul_koszulD_mul (hρπ : R.IsGKModule ρ π) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (zs : List κ)
    (he : ∀ z ∈ zs, ∃ Z ∈ R.realKAlgebra, e z = (1 : ℂ) ⊗ₜ[ℝ] Z)
    (hQ : ∀ j, (R.complexPInclusion ∘ₗ R.complexPProjection) (e j) = if j ∈ zs then 0 else e j) :
    𝒥 * 𝒫 * (R.koszulD bW bΛ π e * (𝒥 * 𝒫)) = R.koszulD bW bΛ π e * (𝒥 * 𝒫) := by
  have hE := R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ
  have hJP := R.koszulExterior_transposeMap_mul_kMatrixDensity bW bΛ hρπ
  have hX := R.kMatrixDensity_mul_mul_kMatrixDensity (R.koszulKMatrix ρ bW bΛ) hE
    (R.koszulD bW bΛ π e * 𝒥) fun k => mul_mul_comm_of (A := 𝕄)
      (R.kMatrixTranslate_mul_koszulD bW bΛ hρπ k e)
      (R.kMatrixTranslate_mul_koszulExterior_transposeMap bW bΛ k)
  have hY : ∀ z ∈ zs, R.koszulContr bW bΛ (e z) * (𝒥 * 𝒫) = 0 := fun z hz =>
    mul_mul_eq_zero_of (A := 𝕄) (R.koszulContr_mul_koszulExterior_transposeMap bW bΛ e zs hQ hz)
  have hN : ∀ z ∈ zs, (R.testDiagonal (ιW × ιΛ) (e z) + R.koszulModuleAction bW bΛ π (e z) +
      lam (L := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) e (e z)) *
        (𝒥 * 𝒫) = 0 := by
    intro z hz
    obtain ⟨Z, hZ, hez⟩ := he z hz
    rw [hez]
    exact add_add_mul_mul_eq_zero (A := 𝕄) (R.koszul_add_lam_mul_kMatrixDensity bW bΛ hρπ hZ e) hJP
  have h0 := basicProj_mul_koszulDOp_mul (A := 𝕄) e (R.isCAR_koszul bW bΛ)
  have h1 := h0 (R.testDiagonal (ιW × ιΛ)) (R.koszulModuleAction bW bΛ π)
    (R.commutesCAR_testDiagonal bW bΛ) (R.commutesCAR_koszulModuleAction bW bΛ π) zs _ hY hN
  rw [R.basicProj_koszul_eq bW bΛ e zs hQ] at h1
  exact mul_mul_of_basic (A := 𝕄) hX h1

/-- **`P H P = H P`** for `P = J P_K`. -/
theorem basic_mul_koszulH_mul (hρπ : R.IsGKModule ρ π) {κ : Type*} [DecidableEq κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (zs : List κ)
    (hQ : ∀ j, (R.complexPInclusion ∘ₗ R.complexPProjection) (e j) = if j ∈ zs then 0 else e j)
    {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ}
    (hY : B.IsAdaptedBasis Y s') :
    𝒥 * 𝒫 * (R.koszulH bW bΛ π Y s' * (𝒥 * 𝒫)) = R.koszulH bW bΛ π Y s' * (𝒥 * 𝒫) := by
  have hE := R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ
  have hX := R.kMatrixDensity_mul_mul_kMatrixDensity (R.koszulKMatrix ρ bW bΛ) hE
    (R.koszulH bW bΛ π Y s' * 𝒥) fun k => mul_mul_comm_of (A := 𝕄)
      (R.kMatrixTranslate_mul_koszulH bW bΛ hρπ k hY)
      (R.kMatrixTranslate_mul_koszulExterior_transposeMap bW bΛ k)
  have hYc : ∀ z ∈ zs, R.koszulContr bW bΛ (e z) * (𝒥 * 𝒫) = 0 := fun z hz =>
    mul_mul_eq_zero_of (A := 𝕄) (R.koszulContr_mul_koszulExterior_transposeMap bW bΛ e zs hQ hz)
  have h0 := basicProj_mul_koszulHOp_mul (A := 𝕄) e (R.isCAR_koszul bW bΛ)
  have h1 := h0 (R.testDiagonal (ιW × ιΛ)) (R.koszulModuleAction bW bΛ π)
    (R.commutesCAR_testDiagonal bW bΛ) (R.commutesCAR_koszulModuleAction bW bΛ π)
    (fun a => (s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) (fun a => (1 : ℂ) ⊗ₜ[ℝ] Y a) zs _ hYc
  rw [R.basicProj_koszul_eq bW bΛ e zs hQ] at h1
  exact mul_mul_of_basic (A := 𝕄) hX h1

/-- **`Γ d = -(d Γ)`** for the grading `Γ = 1 ⊗ γ`. -/
theorem koszulExterior_gradeInv_mul_koszulD {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) :
    R.koszulExterior bW bΛ (gradeInv R.complexLieAlgebra) * R.koszulD bW bΛ π e =
      -(R.koszulD bW bΛ π e * R.koszulExterior bW bΛ (gradeInv R.complexLieAlgebra)) := by
  have h0 := map_mul_koszulDOp_eq_neg (A := 𝕄) (R.koszulExterior bW bΛ)
    (gradeInv R.complexLieAlgebra) (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra)
    gradeInv_mul_extMul gradeInv_mul_contr e
  have h1 := h0 (R.testDiagonal (ιW × ιΛ)) (R.koszulModuleAction bW bΛ π)
    (fun x => (R.commute_testDiagonal_koszulExterior bW bΛ x _).symm.eq)
    (fun x => (R.commute_koszulModule_koszulExterior bW bΛ (π x) _).symm.eq)
  exact h1

/-- **`Γ P = P Γ`**. -/
theorem koszulExterior_gradeInv_mul_basic (hρπ : R.IsGKModule ρ π) :
    R.koszulExterior bW bΛ (gradeInv R.complexLieAlgebra) * (𝒥 * 𝒫) =
      𝒥 * 𝒫 * R.koszulExterior bW bΛ (gradeInv R.complexLieAlgebra) := by
  refine mul_mul_comm_of (A := 𝕄) ?_ (R.koszulExterior_mul_kMatrixDensity bW bΛ ρ
    (R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ) _
    fun k => R.gradeInv_mul_dualExteriorAdjoint (k : G))
  rw [← map_mul, ← map_mul, gradeInv_mul_map]

end Projection

/-! ### The twist `Θ = θ_W ⊗ Λ(D_ℂ^*)` -/

section Twist

variable {ρ : Representation ℂ R.maximalCompact W} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}

local notation "𝒥" =>
  R.koszulExterior bW bΛ (transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection))
local notation "𝒫" => R.kMatrixDensity (R.koszulKMatrix ρ bW bΛ)

omit [DecidableEq ιW] [DecidableEq ιΛ] in
/-- `σ_*` fixes scalar matrices. -/
theorem mapMatrix_transport_testScalar (σ : R.SmoothKAutomorphism) {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)
    (f : Module.End ℂ V) :
    σ.transport.toAlgHom.mapMatrix (R.testScalar b f) = R.testScalar b f := by
  rw [testScalar_apply, AlgHom.mapMatrix_apply, Matrix.map_map]
  congr 1
  funext c
  exact σ.transport.commutes c

omit [DecidableEq ιW] [DecidableEq ιΛ] in
/-- `σ_*` on the diagonal action: `σ_* diag(x) = diag(D_ℂ x)`. -/
theorem mapMatrix_transport_testDiagonal (σ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : R.complexLieAlgebra) :
    σ.transport.toAlgHom.mapMatrix (R.testDiagonal ι x) =
      R.testDiagonal ι (D.baseChange ℂ x) := by
  rw [testDiagonal_apply, testDiagonal_apply, AlgHom.mapMatrix_apply,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  funext _
  exact σ.transport_envelopingTestAction_ι D hD x

/-- `Θ² = 1`. -/
theorem twist_mul_self (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θW : Module.End ℂ W) (hθ2 : θW * θW = 1) :
    R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) =
      1 :=
  mul_self_eq_one_of (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _)
    (by rw [← map_mul, hθ2, map_one])
    (by rw [← map_mul, R.transposeMap_diff_mul_self σ hσ D hD, map_one])

/-- **`Θ d = σ_*(d) Θ`.** -/
theorem twist_mul_koszulD (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θW : Module.End ℂ W) (hθπ : ∀ x, θW * π x = π (D.baseChange ℂ x) * θW)
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra) :
    R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
        R.koszulD bW bΛ π e =
      σ.transport.toAlgHom.mapMatrix (R.koszulD bW bΛ π e) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
  have hinv : Function.Involutive (D.baseChange ℂ) := fun x =>
    LinearMap.congr_fun (baseChange_diff_comp_self σ hσ D hD) x
  let Bq : R.complexLieAlgebra ≃ₗ[ℂ] R.complexLieAlgebra := LinearEquiv.ofInvolutive _ hinv
  have hBq : ∀ x, Bq x = D.baseChange ℂ x := fun _ => rfl
  have hBqs : ∀ x, Bq.symm x = D.baseChange ℂ x := fun x =>
    Bq.symm_apply_eq.2 (hinv x).symm
  have hB : ∀ x y, Bq ⁅x, y⁆ = ⁅Bq x, Bq y⁆ := fun x y => baseChange_diff_lie σ hσ D hD x y
  have hfext : ∀ φ, σ.transport.toAlgHom.mapMatrix (R.koszulExt bW bΛ φ) = R.koszulExt bW bΛ φ :=
    fun φ => by
      rw [koszulExt_apply, koszulExterior_apply]
      exact R.mapMatrix_transport_testScalar σ _ _
  have hfcon : ∀ x, σ.transport.toAlgHom.mapMatrix (R.koszulContr bW bΛ x) =
      R.koszulContr bW bΛ x := fun x => by
    rw [koszulContr_apply, koszulExterior_apply]
    exact R.mapMatrix_transport_testScalar σ _ _
  have hext : ∀ φ : Module.Dual ℂ R.complexLieAlgebra,
      R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
          R.koszulExt bW bΛ φ =
        R.koszulExt bW bΛ (φ ∘ₗ (Bq.symm : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)) *
          (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
    intro φ
    refine mul2_of_right (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _) ?_
    have hφ : (D.baseChange ℂ).dualMap φ =
        φ ∘ₗ (Bq.symm : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) :=
      LinearMap.ext fun x => by
        rw [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hBqs]
    rw [koszulExt_apply, koszulExt_apply, ← map_mul, ← map_mul, transposeMap_mul_extMul, hφ]
  have hcon : ∀ x, R.koszulModule bW bΛ θW *
        R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) * R.koszulContr bW bΛ x =
      R.koszulContr bW bΛ (Bq x) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
    intro x
    refine mul2_of_right (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _) ?_
    have h := transposeMap_mul_contr (D.baseChange ℂ) (D.baseChange ℂ x)
    rw [hinv x] at h
    rw [koszulContr_apply, koszulContr_apply, ← map_mul, ← map_mul, hBq, h]
  have hT : ∀ x, R.koszulModule bW bΛ θW *
        R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) * R.testDiagonal (ιW × ιΛ) x =
      σ.transport.toAlgHom.mapMatrix (R.testDiagonal (ιW × ιΛ) (Bq x)) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
    intro x
    rw [R.mapMatrix_transport_testDiagonal σ D hD, hBq, hinv x]
    exact mul2_of_left (A := 𝕄) (R.commute_testDiagonal_koszulExterior bW bΛ x _).symm
      (R.commute_testDiagonal_koszulModule bW bΛ x _).symm.eq
  have hM : ∀ x, R.koszulModule bW bΛ θW *
        R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) * R.koszulModuleAction bW bΛ π x =
      σ.transport.toAlgHom.mapMatrix (R.koszulModuleAction bW bΛ π (Bq x)) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
    intro x
    have hσM : σ.transport.toAlgHom.mapMatrix (R.koszulModuleAction bW bΛ π (Bq x)) =
        R.koszulModuleAction bW bΛ π (Bq x) := by
      rw [koszulModuleAction_apply, koszulModule_apply]
      exact R.mapMatrix_transport_testScalar σ _ _
    rw [hσM]
    refine mul2_of_left (A := 𝕄) (R.commute_koszulModule_koszulExterior bW bΛ _ _).symm ?_
    rw [koszulModuleAction_apply, koszulModuleAction_apply, ← map_mul, ← map_mul, hBq, hθπ]
  have h0 := mul_koszulDOp_eq_map (A := 𝕄) (ext := R.koszulExt bW bΛ)
    (con := R.koszulContr bW bΛ) e σ.transport.toAlgHom.mapMatrix hfext hfcon Bq hB
  have h1 := h0 _ hext hcon (R.testDiagonal (ιW × ιΛ)) (R.koszulModuleAction bW bΛ π) hT hM
  exact h1

/-- **`Θ P = σ_*(P) Θ`** for `P = J P_K`. -/
theorem twist_mul_basic (hρπ : R.IsGKModule ρ π) (σ : R.SmoothKAutomorphism)
    (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (θW : Module.End ℂ W) (hθρ : ∀ k, θW * ρ k = ρ (σ.kRestrict k) * θW) :
    R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
        (𝒥 * 𝒫) =
      σ.transport.toAlgHom.mapMatrix (𝒥 * 𝒫) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
  have hE := R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ
  have hQD : (R.complexPInclusion ∘ₗ R.complexPProjection) ∘ₗ D.baseChange ℂ =
      D.baseChange ℂ ∘ₗ (R.complexPInclusion ∘ₗ R.complexPProjection) := by
    rw [LinearMap.comp_assoc, complexPProjection_comp_diff σ hσ D hD, ← LinearMap.comp_assoc,
      ← diff_comp_complexPInclusion σ hσ D hD, LinearMap.comp_assoc]
  have hJ : R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
      𝒥 = 𝒥 * (R.koszulModule bW bΛ θW *
        R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
    refine mul2_of_left (A := 𝕄) ?_ (R.commute_koszulModule_koszulExterior bW bΛ θW _).eq
    change _ * _ = _ * _
    rw [← map_mul, ← map_mul, transposeMap_comp, transposeMap_comp, hQD]
  have hT0 : R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) =
      (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (TensorProduct.map θW (transposeMap (D.baseChange ℂ)))).map
          (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
    rw [← testScalar_apply, testScalar_map]
  have hk : ∀ k, σ.kRestrict k = σ.kRestrict.symm k := fun k => Subtype.ext (by
    rw [SmoothKAutomorphism.coe_kRestrict_apply, SmoothKAutomorphism.coe_kRestrict_symm_apply]
    exact ((MulEquiv.symm_apply_eq _).2
      (apply_apply_of_isIdOrInvolutionInverse σ hσ D hD k).symm).symm)
  have hE' : ∀ α β, Continuous fun k => R.koszulKMatrix ρ bW bΛ (σ.kRestrict.symm k) α β :=
    fun α β => (hE α β).comp σ.kRestrict.symm.continuous
  have hP : R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
      𝒫 = R.kMatrixDensity (fun k => R.koszulKMatrix ρ bW bΛ (σ.kRestrict.symm k)) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) := by
    rw [hT0, R.map_algebraMap_mul_kMatrixDensity _ _ hE,
      R.kMatrixDensity_mul_map_algebraMap _ hE']
    congr 1
    funext k
    rw [R.toMatrix_map_mul_koszulKMatrix ρ bW bΛ σ hσ D hD θW hθρ k, hk]
  have hJσ : σ.transport.toAlgHom.mapMatrix 𝒥 = 𝒥 := by
    rw [koszulExterior_apply]
    exact R.mapMatrix_transport_testScalar σ _ _
  have hPσ : σ.transport.toAlgHom.mapMatrix 𝒫 =
      R.kMatrixDensity (fun k => R.koszulKMatrix ρ bW bΛ (σ.kRestrict.symm k)) := by
    rw [AlgHom.mapMatrix_apply]
    exact R.map_transport_kMatrixDensity σ _ hE
  have hMP : σ.transport.toAlgHom.mapMatrix (𝒥 * 𝒫) =
      𝒥 * R.kMatrixDensity (fun k => R.koszulKMatrix ρ bW bΛ (σ.kRestrict.symm k)) := by
    simp only [map_mul, hJσ, hPσ]
  rw [hMP]
  exact mul_mul_eq_of (A := 𝕄) hJ hP

/-- `Θ` as a scalar matrix: the matrix of `θ_W ⊗ Λ(D_ℂ^*)`. -/
theorem twist_eq (θW : Module.End ℂ W) (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) :
    R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) =
      (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (TensorProduct.map θW (transposeMap (D.baseChange ℂ)))).map
          (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
  rw [← testScalar_apply, testScalar_map]

end Twist

/-! ### Membership in `R(𝔤, K)` and the supertrace -/

section Supertrace

variable {ρ : Representation ℂ R.maximalCompact W} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}

local notation "𝒥" =>
  R.koszulExterior bW bΛ (transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection))
local notation "𝒫" => R.kMatrixDensity (R.koszulKMatrix ρ bW bΛ)
local notation "𝒮" => AlgHom.range (AlgHom.mapMatrix (m := ιW × ιΛ)
  (Subalgebra.val (AlgHom.range R.envelopingTestAction)))
local notation "𝒢" => Matrix.map (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
  (LinearMap.lTensor W (gradeInv R.complexLieAlgebra)))
    (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions))

omit [DecidableEq ιW] [DecidableEq ιΛ] in
theorem testScalar_mem_range {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℂ V) (f : Module.End ℂ V) :
    R.testScalar b f ∈ (R.envelopingTestAction.range.val.mapMatrix (m := ι)).range := by
  rw [testScalar_apply]
  exact R.map_algebraMap_mem_range _

omit [DecidableEq ιW] [DecidableEq ιΛ] in
theorem testDiagonal_mem_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : R.complexLieAlgebra) :
    R.testDiagonal ι x ∈ (R.envelopingTestAction.range.val.mapMatrix (m := ι)).range :=
  mem_range_mapMatrix_val _ fun i j => by
    rw [testDiagonal_apply, Matrix.diagonal_apply]
    split_ifs
    · exact AlgHom.mem_range_self _ _
    · exact zero_mem _

theorem koszulExterior_mem_range (f : Module.End ℂ (DualExterior R.complexLieAlgebra)) :
    R.koszulExterior bW bΛ f ∈ 𝒮 := by
  rw [koszulExterior_apply]
  exact R.testScalar_mem_range _ _

theorem koszulD_mem_range {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra) :
    R.koszulD bW bΛ π e ∈ 𝒮 := by
  have hext : ∀ φ, R.koszulExt bW bΛ φ ∈ 𝒮 := fun φ => R.koszulExterior_mem_range bW bΛ _
  have hcon : ∀ x, R.koszulContr bW bΛ x ∈ 𝒮 := fun x => R.koszulExterior_mem_range bW bΛ _
  have hT : ∀ x, R.testDiagonal (ιW × ιΛ) x ∈ 𝒮 := fun x => R.testDiagonal_mem_range x
  have hM : ∀ x, R.koszulModuleAction bW bΛ π x ∈ 𝒮 := fun x => by
    rw [koszulModuleAction_apply, koszulModule_apply]
    exact R.testScalar_mem_range _ _
  have h0 := koszulDOp_mem_of (A := 𝕄) e (· ∈ 𝒮) (fun a b ha hb => Subalgebra.add_mem _ ha hb)
    (fun a b ha hb => Subalgebra.mul_mem _ ha hb) (fun c => Subalgebra.algebraMap_mem _ c) hext hcon
    (R.testDiagonal (ιW × ιΛ)) (R.koszulModuleAction bW bΛ π) hT hM
  exact h0

theorem koszulH_mem_range {N : ℕ} (Y : Fin N → R.lieAlgebra) (s' : Fin N → ℝ) :
    R.koszulH bW bΛ π Y s' ∈ 𝒮 := by
  have hcon : ∀ x, R.koszulContr bW bΛ x ∈ 𝒮 := fun x => R.koszulExterior_mem_range bW bΛ _
  have hT : ∀ x, R.testDiagonal (ιW × ιΛ) x ∈ 𝒮 := fun x => R.testDiagonal_mem_range x
  have hM : ∀ x, R.koszulModuleAction bW bΛ π x ∈ 𝒮 := fun x => by
    rw [koszulModuleAction_apply, koszulModule_apply]
    exact R.testScalar_mem_range _ _
  have h0 := koszulHOp_mem_of (A := 𝕄) (μ := Fin N) (· ∈ 𝒮)
    (fun a b ha hb => Subalgebra.add_mem _ ha hb)
    (fun a b ha hb => Subalgebra.mul_mem _ ha hb) (fun c => Subalgebra.algebraMap_mem _ c) hcon
    (R.testDiagonal (ιW × ιΛ)) (R.koszulModuleAction bW bΛ π) hT hM
  unfold koszulH
  exact h0 _ _

/-- **Entries of `M P_K Θ` lie in `R(𝔤, K)`** for `M` with entries in `U(𝔤_ℂ)` and `Θ`
scalar. -/
theorem mul_kMatrixDensity_mul_mem (hρπ : R.IsGKModule ρ π) {M : 𝕄} (hM : M ∈ 𝒮)
    (Θ0 : Matrix (ιW × ιΛ) (ιW × ιΛ) ℂ) (α β : ιW × ιΛ) :
    (M * 𝒫 * Θ0.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions))) α β ∈
      R.kFiniteDistributionAlgebra := by
  have hE := R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ
  have h : M * 𝒫 * Θ0.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) =
      M * R.kMatrixDensity (fun k => 1 * R.koszulKMatrix ρ bW bΛ k * Θ0) := by
    rw [mul_assoc, R.kMatrixDensity_mul_map_algebraMap _ hE]
    simp only [one_mul]
  rw [h]
  exact R.mul_kMatrixDensity_mem (R.koszulKMatrix ρ bW bΛ) hE M
    (fun i j => apply_mem_of_mem_range_mapMatrix_val _ hM i j) 1 Θ0 α β

theorem gradeInv_eq : 𝒢 = R.koszulExterior bW bΛ (gradeInv R.complexLieAlgebra) := by
  rw [koszulExterior_apply, testScalar_apply]

/-- The supertrace `τ = ∑ᵢ (Γ P Θ)ᵢᵢ` lies in `R(𝔤, K)`. -/
theorem sum_supertrace_mem (hρπ : R.IsGKModule ρ π) (θW : Module.End ℂ W)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) :
    ∑ i, (𝒢 * (𝒥 * 𝒫) *
      (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)))) i i ∈
        R.kFiniteDistributionAlgebra := by
  have hG : 𝒢 * 𝒥 ∈ 𝒮 :=
    Subalgebra.mul_mem _ (R.map_algebraMap_mem_range _) (R.koszulExterior_mem_range bW bΛ _)
  refine sum_mem fun i _ => ?_
  have h : 𝒢 * (𝒥 * 𝒫) *
      (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) =
      𝒢 * 𝒥 * 𝒫 * (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        (TensorProduct.map θW (transposeMap (D.baseChange ℂ)))).map
          (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
    rw [R.twist_eq bW bΛ θW D, ← mul_assoc]
  rw [h]
  exact R.mul_kMatrixDensity_mul_mem bW bΛ hρπ hG _ i i

/-- The entries of `d P` lie in `R(𝔤, K)`. -/
theorem koszulD_entry_mem (hρπ : R.IsGKModule ρ π) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (i j : ιW × ιΛ) :
    (R.koszulD bW bΛ π e * (𝒥 * 𝒫)) i j ∈ R.kFiniteDistributionAlgebra := by
  have hM : R.koszulD bW bΛ π e * 𝒥 ∈ 𝒮 :=
    Subalgebra.mul_mem _ (R.koszulD_mem_range bW bΛ e) (R.koszulExterior_mem_range bW bΛ _)
  have h : R.koszulD bW bΛ π e * (𝒥 * 𝒫) = R.koszulD bW bΛ π e * 𝒥 * 𝒫 *
      (1 : Matrix (ιW × ιΛ) (ιW × ιΛ) ℂ).map
        (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_assoc]
  rw [h]
  exact R.mul_kMatrixDensity_mul_mem bW bΛ hρπ hM 1 i j

/-- The entries of `Γ H P Θ` lie in `R(𝔤, K)`. -/
theorem koszulH_entry_mem (hρπ : R.IsGKModule ρ π) (θW : Module.End ℂ W)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) {N : ℕ} (Y : Fin N → R.lieAlgebra) (s' : Fin N → ℝ)
    (i j : ιW × ιΛ) :
    (𝒢 * (R.koszulH bW bΛ π Y s' * (𝒥 * 𝒫)) *
      (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)))) i j ∈
        R.kFiniteDistributionAlgebra := by
  have hM : 𝒢 * R.koszulH bW bΛ π Y s' * 𝒥 ∈ 𝒮 :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (R.map_algebraMap_mem_range _)
      (R.koszulH_mem_range bW bΛ Y s')) (R.koszulExterior_mem_range bW bΛ _)
  have h : 𝒢 * (R.koszulH bW bΛ π Y s' * (𝒥 * 𝒫)) *
      (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) =
      𝒢 * R.koszulH bW bΛ π Y s' * 𝒥 * 𝒫 *
        (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
          (TensorProduct.map θW (transposeMap (D.baseChange ℂ)))).map
            (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
    rw [R.twist_eq bW bΛ θW D]
    simp only [mul_assoc]
  rw [h]
  exact R.mul_kMatrixDensity_mul_mem bW bΛ hρπ hM _ i j

/-- **The supertrace as a measure**: if `tr((ρ(k) θ_W) ⊗ (γ Λ(Q^*) Λ(Ad(k)^{-*}) Λ(D_ℂ^*))) = h(k)`
on `K`, then `∑ᵢ (Γ P Θ)ᵢᵢ` is the operator of `h dk`. -/
theorem sum_supertrace_eq_densityOperator (hρπ : R.IsGKModule ρ π) (θW : Module.End ℂ W)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (h : G → ℂ)
    (htr : ∀ k : R.maximalCompact, LinearMap.trace ℂ _ (TensorProduct.map (ρ k * θW)
      (gradeInv R.complexLieAlgebra *
        transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection) *
        R.dualExteriorAdjoint k * transposeMap (D.baseChange ℂ))) = h k) :
    ∑ i, (𝒢 * (𝒥 * 𝒫) *
      (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)))) i i =
        R.densityOperator h := by
  have hE := R.continuous_koszulKMatrix_apply_of_isGKModule hρπ bW bΛ
  have hC : 𝒢 * 𝒥 = (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
      ((gradeInv R.complexLieAlgebra *
        transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection)).lTensor W)).map
          (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) := by
    rw [R.gradeInv_eq bW bΛ, ← map_mul, koszulExterior_apply, testScalar_apply]
  rw [R.twist_eq bW bΛ θW D, ← mul_assoc, hC, R.map_algebraMap_mul_kMatrixDensity _ _ hE,
    R.kMatrixDensity_mul_map_algebraMap _ (continuous_mul_apply hE _)]
  show Matrix.trace (R.kMatrixDensity _) = _
  rw [R.trace_kMatrixDensity _ (continuous_mul_mul_apply hE _ _)]
  refine R.densityOperator_congr fun k => ?_
  have hmap : (gradeInv R.complexLieAlgebra *
      transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection)).lTensor W *
        TensorProduct.map (ρ k) (R.dualExteriorAdjoint (k : G)) *
          TensorProduct.map θW (transposeMap (D.baseChange ℂ)) =
      TensorProduct.map (ρ k * θW) (gradeInv R.complexLieAlgebra *
        transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection) *
        R.dualExteriorAdjoint k * transposeMap (D.baseChange ℂ)) := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
  have e1 : LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
      ((gradeInv R.complexLieAlgebra *
        transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection)).lTensor W *
          TensorProduct.map (ρ k) (R.dualExteriorAdjoint (k : G)) *
            TensorProduct.map θW (transposeMap (D.baseChange ℂ))) =
      LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
        ((gradeInv R.complexLieAlgebra *
          transposeMap (R.complexPInclusion ∘ₗ R.complexPProjection)).lTensor W) *
        R.koszulKMatrix ρ bW bΛ k *
        LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
          (TensorProduct.map θW (transposeMap (D.baseChange ℂ))) := by
    simp only [LinearMap.toMatrix_mul, R.koszulKMatrix_eq_toMatrix]
  simp only [kExtend_coe]
  exact (congrArg Matrix.trace e1.symm).trans
    ((congrArg (fun f => Matrix.trace (LinearMap.toMatrix (bW.tensorProduct bΛ)
      (bW.tensorProduct bΛ) f)) hmap).trans
      ((LinearMap.trace_eq_matrix_trace ℂ (bW.tensorProduct bΛ) _).symm.trans (htr k)))

/-- **The Casimir relation for the supertrace of the Koszul complex**: with `d`, `H`, `P = J P_K`,
`Γ = 1 ⊗ γ`, `Θ = θ_W ⊗ Λ(D_ℂ^*)`, the supertrace `τ = ∑ᵢ (Γ P Θ)ᵢᵢ` and `Ω τ` lie in `R(𝔤, K)`
and `Ω τ - w τ` is a sum of twisted commutators. -/
theorem exists_twistedCommutator_koszul (hρπ : R.IsGKModule ρ π) (θW : Module.End ℂ W)
    (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (hθπ : ∀ x, θW * π x = π (D.baseChange ℂ x) * θW)
    (hθρ : ∀ k, θW * ρ k = ρ (σ.kRestrict k) * θW) (hθ2 : θW * θW = 1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℂ R.complexLieAlgebra)
    (zs : List κ) (he : ∀ z ∈ zs, ∃ Z ∈ R.realKAlgebra, e z = (1 : ℂ) ⊗ₜ[ℝ] Z)
    (hQ : ∀ j, (R.complexPInclusion ∘ₗ R.complexPProjection) (e j) = if j ∈ zs then 0 else e j)
    {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ}
    (hY : B.IsAdaptedBasis Y s') (w : ℂ)
    (hw : UniversalEnvelopingAlgebra.lift ℂ π (R.casimir Y s') =
      algebraMap ℂ (Module.End ℂ W) w) :
    ∃ a b : R.kFiniteDistributionAlgebra,
      (a : Module.End ℂ R.smoothTestFunctions) = ∑ i, (𝒢 * (𝒥 * 𝒫) *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)))) i i ∧
      (b : Module.End ℂ R.smoothTestFunctions) =
        R.envelopingTestAction (R.casimir Y s') * (a : Module.End ℂ R.smoothTestFunctions) ∧
      b - w • a ∈ Langlands.twistedCommutatorSubgroup R.kFiniteDistributionAlgebra
        σ.distributionTransport := by
  have hσr : ∀ T, σ.transport.toAlgHom.toRingHom (σ.transport.toAlgHom.toRingHom T) = T :=
    R.transport_transport σ hσ D hD
  have hdH := R.koszulD_mul_koszulH_add bW bΛ π e hY w hw
  have hPd := R.basic_mul_koszulD_mul bW bΛ hρπ e zs he hQ
  have hPH := R.basic_mul_koszulH_mul bW bΛ hρπ e zs hQ hY
  have hΓd : 𝒢 * R.koszulD bW bΛ π e = -(R.koszulD bW bΛ π e * 𝒢) :=
    R.koszulExterior_gradeInv_mul_koszulD bW bΛ e
  have hΓP : 𝒢 * (𝒥 * 𝒫) = 𝒥 * 𝒫 * 𝒢 := R.koszulExterior_gradeInv_mul_basic bW bΛ hρπ
  have hΘ2 := R.twist_mul_self bW bΛ σ hσ D hD θW hθ2
  have hΘd : R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
      R.koszulD bW bΛ π e = (R.koszulD bW bΛ π e).map σ.transport.toAlgHom.toRingHom *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) :=
    R.twist_mul_koszulD bW bΛ σ hσ D hD θW hθπ e
  have hΘP : R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)) *
      (𝒥 * 𝒫) = (𝒥 * 𝒫).map σ.transport.toAlgHom.toRingHom *
        (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ))) :=
    R.twist_mul_basic bW bΛ hρπ σ hσ D hD θW hθρ
  have m0 := casimir_supertrace_eq (R := Module.End ℂ R.smoothTestFunctions) (n := ιW × ιΛ)
    σ.transport.toAlgHom.toRingHom hσr
    (LinearMap.toMatrix (bW.tensorProduct bΛ) (bW.tensorProduct bΛ)
      ((gradeInv R.complexLieAlgebra).lTensor W))
    (R.koszulD bW bΛ π e) (R.koszulH bW bΛ π Y s') (𝒥 * 𝒫)
    (R.koszulModule bW bΛ θW * R.koszulExterior bW bΛ (transposeMap (D.baseChange ℂ)))
    (R.envelopingTestAction (R.casimir Y s')) w
  have hmaster := m0 hdH hPd hPH hΓd hΓP hΘ2 hΘd hΘP
  have hτ := R.sum_supertrace_mem bW bΛ hρπ θW D
  have hx : ∀ i j, σ.transport.toAlgHom.toRingHom ((R.koszulD bW bΛ π e * (𝒥 * 𝒫)) i j) ∈
      R.kFiniteDistributionAlgebra := fun i j =>
    R.transport_mem_kFiniteDistributionAlgebra σ (R.koszulD_entry_mem bW bΛ hρπ e i j)
  have hy := R.koszulH_entry_mem bW bΛ hρπ θW D Y s'
  exact exists_twistedCommutator_of_eq R.kFiniteDistributionAlgebra σ.distributionTransport _ _ w
    _ _ hτ hx hy hmaster

end Supertrace

end Koszul

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

/-- **`EulerPoincareCasimirCommutatorStatement` holds.** -/
theorem eulerPoincareCasimirCommutator {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) :
    EulerPoincareCasimirCommutatorStatement.{u, v, w} R := by
  intro σ hσ D hD B _hBD N Y s' hY _hcent F hFfin ρF dF hF θF hθ hθ2 w hw
  have : FiniteDimensional ℂ F.toFrechet.Space := hFfin
  obtain ⟨κ, _, _, e, zs, he, hQ⟩ := R.exists_kpBasis
  obtain ⟨a, b, ha, hb, hab⟩ := R.exists_twistedCommutator_koszul
    (Module.finBasis ℂ (harishChandraSpace R F.toFrechet))
    (Module.finBasis ℂ (DualExterior R.complexLieAlgebra)) hF.2.2
    (R.harishChandraRestrict F θF.toLinearMap) σ hσ D hD
    (R.harishChandraRestrict_mul_dF hF σ D hD θF hθ) (R.harishChandraRestrict_mul_ρF hF σ θF hθ)
    (R.harishChandraRestrict_mul_self θF hθ2) e zs he hQ hY w hw
  refine ⟨a, b, ha.trans ?_, hb, hab⟩
  exact R.sum_supertrace_eq_densityOperator _ _ hF.2.2 _ D _
    (fun k => R.trace_map_eq_lefschetzDensity hF σ hσ D hD θF k)

end Langlands.RealReductive
