import Langlands.RingTheory.TwistedHattoriStallingsTrace.DualFamily

/-!
# The twisted trace under a change of dual family

Let `B` be a ring (unital, not necessarily commutative) and `θ : B →+* B` a ring endomorphism.
The class of `Σ_i f_i(φ(x_i))` in the twisted cocentre `B_θ` does not depend on the finite dual
family `(x_i, f_i)`. The basic computation is
`Langlands.twistedTraceOfFamily_comp_eq_comp`: for dual families `(x_i, f_i)` of `P` and
`(y_j, g_j)` of `Q`, a `B`-linear `a : P → Q` and a `θ`-semilinear `b : Q → P`,

`[Σ_i f_i(b(a(x_i)))] = [Σ_j g_j(a(b(y_j)))]` in `B_θ`.

With `a = id` it is the independence of the family
(`Langlands.twistedTraceOfFamily_eq_of_dualFamily`,
`Langlands.twistedTraceOfFamily_eq_twistedTrace`); with the chosen families it is the trace
property `tr_θ(b ∘ a) = tr_θ(a ∘ b)` (`Langlands.twistedTrace_comp_comm`). The file also proves
that the trace is additive (`Langlands.twistedTrace_add`, `twistedTrace_zero`), that the trace of
an endomorphism of `P₁ × P₂` preserving both summands is the sum of the traces of its components
(`Langlands.twistedTrace_prod`), that
`tr_θ(z • φ) = z · tr_θ(φ)` for central `z` (`Langlands.twistedTrace_eq_centralMul`), and that
on a module with a finite basis the trace is the class of the sum of the diagonal entries of the
matrix of `φ` (`Langlands.twistedTrace_eq_sum_repr`).
-/

namespace Langlands

universe u v w w₁ w₂

section ChangeOfFamily

variable {B : Type u} [Ring B] {θ : B →+* B}
  {P : Type v} [AddCommGroup P] [Module B P] {Q : Type w} [AddCommGroup Q] [Module B Q]

/-- The basic step: for a dual family `(y_j, g_j)` of `Q`, a `θ`-semilinear `b : Q → P`, a
linear form `l` on `P` and `q ∈ Q`, the classes of `l (b q)` and of `Σ_j l (b y_j) * g_j(q)` in
`B_θ` agree. Indeed `l (b q) = Σ_j θ(g_j(q)) * l (b y_j)`, and
`[θ(g_j(q)) * l (b y_j)] = [l (b y_j) * g_j(q)]` is the defining relation of `B_θ`. -/
theorem twistedCocentre_mk_apply_semilinear {J : Type w₂} [Fintype J] {y : J → Q}
    {g : J → (Q →ₗ[B] B)} (hy : ∀ q : Q, ∑ j, g j q • y j = q) (b : Q →ₛₗ[θ] P)
    (l : P →ₗ[B] B) (q : Q) :
    TwistedCocentre.mk θ (l (b q)) = TwistedCocentre.mk θ (∑ j, l (b (y j)) * g j q) := by
  conv_lhs => rw [← hy q]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => TwistedCocentre.mk_mul_comm θ _ _

/-- Change of family with a factorization: for dual families `(x_i, f_i)` of `P` and
`(y_j, g_j)` of `Q`, a `B`-linear `a : P → Q` and a `θ`-semilinear `b : Q → P`, the class of
`Σ_i f_i(b(a(x_i)))` equals the class of `Σ_j g_j(a(b(y_j)))`. -/
theorem twistedTraceOfFamily_comp_eq_comp {I : Type w₁} [Fintype I] {x : I → P}
    {f : I → (P →ₗ[B] B)} (hx : ∀ p : P, ∑ i, f i p • x i = p) {J : Type w₂} [Fintype J]
    {y : J → Q} {g : J → (Q →ₗ[B] B)} (hy : ∀ q : Q, ∑ j, g j q • y j = q) (a : P →ₗ[B] Q)
    (b : Q →ₛₗ[θ] P) :
    twistedTraceOfFamily x f (b.comp a) = twistedTraceOfFamily y g (a.comp b) := by
  unfold twistedTraceOfFamily
  rw [TwistedCocentre.mk_sum]
  simp only [LinearMap.comp_apply]
  rw [Finset.sum_congr rfl fun i _ => twistedCocentre_mk_apply_semilinear hy b (f i) (a (x i)),
    ← TwistedCocentre.mk_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← hx (b (y j))]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Independence of the family: two finite dual families of `P` give the same class
`[Σ_i f_i(φ(x_i))]` for every `θ`-semilinear endomorphism `φ`. -/
theorem twistedTraceOfFamily_eq_of_dualFamily {I : Type w₁} [Fintype I] {x : I → P}
    {f : I → (P →ₗ[B] B)} (hx : ∀ p : P, ∑ i, f i p • x i = p) {J : Type w₂} [Fintype J]
    {y : J → P} {g : J → (P →ₗ[B] B)} (hy : ∀ p : P, ∑ j, g j p • y j = p)
    (φ : P →ₛₗ[θ] P) :
    twistedTraceOfFamily x f φ = twistedTraceOfFamily y g φ := by
  simpa using twistedTraceOfFamily_comp_eq_comp hx hy LinearMap.id φ

/-- The twisted trace can be computed with any finite dual family. -/
theorem twistedTraceOfFamily_eq_twistedTrace [Module.Finite B P] [Module.Projective B P]
    {I : Type w₁} [Fintype I] {x : I → P} {f : I → (P →ₗ[B] B)}
    (hx : ∀ p : P, ∑ i, f i p • x i = p) (φ : P →ₛₗ[θ] P) :
    twistedTraceOfFamily x f φ = twistedTrace φ :=
  twistedTraceOfFamily_eq_of_dualFamily hx (FiniteDualFamily.choose B P).sum_coord_smul φ

/-- The trace property: `tr_θ(b ∘ a) = tr_θ(a ∘ b)` for `B`-linear `a : P → Q` and
`θ`-semilinear `b : Q → P`. -/
theorem twistedTrace_comp_comm [Module.Finite B P] [Module.Projective B P]
    [Module.Finite B Q] [Module.Projective B Q] (a : P →ₗ[B] Q) (b : Q →ₛₗ[θ] P) :
    twistedTrace (b.comp a : P →ₛₗ[θ] P) = twistedTrace (a.comp b : Q →ₛₗ[θ] Q) :=
  twistedTraceOfFamily_comp_eq_comp (FiniteDualFamily.choose B P).sum_coord_smul
    (FiniteDualFamily.choose B Q).sum_coord_smul a b

end ChangeOfFamily

section Additivity

variable {B : Type u} [Ring B] {θ : B →+* B} {P : Type v} [AddCommGroup P] [Module B P]

theorem twistedTraceOfFamily_add {I : Type w₁} [Fintype I] (x : I → P) (f : I → (P →ₗ[B] B))
    (φ ψ : P →ₛₗ[θ] P) :
    twistedTraceOfFamily x f (φ + ψ) = twistedTraceOfFamily x f φ + twistedTraceOfFamily x f ψ := by
  simp only [twistedTraceOfFamily, LinearMap.add_apply, map_add, Finset.sum_add_distrib]

theorem twistedTraceOfFamily_zero {I : Type w₁} [Fintype I] (x : I → P) (f : I → (P →ₗ[B] B)) :
    twistedTraceOfFamily x f (0 : P →ₛₗ[θ] P) = 0 := by
  simp [twistedTraceOfFamily]

/-- For `z` central and `ψ x = z • φ x`, the class `[Σ_i f_i(ψ(x_i))]` is `z` times
`[Σ_i f_i(φ(x_i))]`. -/
theorem twistedTraceOfFamily_eq_centralMul {I : Type w₁} [Fintype I] (x : I → P)
    (f : I → (P →ₗ[B] B)) (z : B) (hz : ∀ b : B, b * z = z * b) (φ ψ : P →ₛₗ[θ] P)
    (h : ∀ y : P, ψ y = z • φ y) :
    twistedTraceOfFamily x f ψ =
      TwistedCocentre.centralMul θ z hz (twistedTraceOfFamily x f φ) := by
  simp only [twistedTraceOfFamily, TwistedCocentre.centralMul_mk, h, map_smul, smul_eq_mul,
    Finset.mul_sum]

variable [Module.Finite B P] [Module.Projective B P]

/-- Additivity of the twisted trace. -/
theorem twistedTrace_add (φ ψ : P →ₛₗ[θ] P) :
    twistedTrace (φ + ψ) = twistedTrace φ + twistedTrace ψ :=
  twistedTraceOfFamily_add _ _ φ ψ

theorem twistedTrace_zero : twistedTrace (0 : P →ₛₗ[θ] P) = 0 :=
  twistedTraceOfFamily_zero _ _

/-- `tr_θ(z • φ) = z · tr_θ(φ)` for a central `z`, with `z • φ` given as a `θ`-semilinear `ψ`
with `ψ x = z • φ x`. -/
theorem twistedTrace_eq_centralMul (z : B) (hz : ∀ b : B, b * z = z * b) (φ ψ : P →ₛₗ[θ] P)
    (h : ∀ y : P, ψ y = z • φ y) :
    twistedTrace ψ = TwistedCocentre.centralMul θ z hz (twistedTrace φ) :=
  twistedTraceOfFamily_eq_centralMul _ _ z hz φ ψ h

/-- On a module with a basis `b` indexed by a finite type, the twisted trace of `φ` is the class
of `Σ_i b.repr (φ (b i)) i`, the sum of the diagonal entries of the matrix of `φ` in `b`. -/
theorem twistedTrace_eq_sum_repr {I : Type w₁} [Fintype I] (b : Module.Basis I B P)
    (φ : P →ₛₗ[θ] P) :
    twistedTrace φ = TwistedCocentre.mk θ (∑ i, b.repr (φ (b i)) i) := by
  rw [← twistedTraceOfFamily_eq_twistedTrace (basis_dualFamily b) φ]
  simp [twistedTraceOfFamily, Module.Basis.coord_apply]

end Additivity

section Prod

/-- The trace of an endomorphism of `P₁ × P₂` preserving both summands is the sum of the traces
of its components: compute it with the dual family of `P₁ × P₂` made of the chosen families of
`P₁` and `P₂`. -/
theorem twistedTrace_prod {B : Type u} [Ring B] {θ : B →+* B}
    {P₁ : Type v} [AddCommGroup P₁] [Module B P₁] [Module.Finite B P₁] [Module.Projective B P₁]
    {P₂ : Type w} [AddCommGroup P₂] [Module B P₂] [Module.Finite B P₂] [Module.Projective B P₂]
    [Module.Finite B (P₁ × P₂)] [Module.Projective B (P₁ × P₂)]
    (φ₁ : P₁ →ₛₗ[θ] P₁) (φ₂ : P₂ →ₛₗ[θ] P₂) (φ : (P₁ × P₂) →ₛₗ[θ] (P₁ × P₂))
    (hφ : ∀ x : P₁ × P₂, φ x = (φ₁ x.1, φ₂ x.2)) :
    twistedTrace φ = twistedTrace φ₁ + twistedTrace φ₂ := by
  rw [← twistedTraceOfFamily_eq_twistedTrace
    (prod_dualFamily (FiniteDualFamily.choose B P₁).sum_coord_smul
      (FiniteDualFamily.choose B P₂).sum_coord_smul) φ,
    twistedTrace_def, twistedTrace_def, twistedTraceOfFamily, ← TwistedCocentre.mk_add,
    Fintype.sum_sum_type]
  simp [hφ]

end Prod

end Langlands
