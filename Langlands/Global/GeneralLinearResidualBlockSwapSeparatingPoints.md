# Continuation of linear functionals from separating values

Let \(f:\mathbb C\to W\) take values in a finite-dimensional complex vector space \(W\), and let
\(e_x\), for \(x\) in a set \(X\), be linear functionals on \(W\) that separate its points. If
each scalar function \(z\mapsto e_x(f(z))\) continues meromorphically from a right half-plane
with a given pole profile on \(\operatorname{Re} z\ge 0\), then so does \(z\mapsto \ell(f(z))\)
for every linear functional \(\ell\) on \(W\). The same holds for residues.

In the intended application \(W\) is the finite-dimensional space of automorphic forms spanned
by the values of an intertwining operator \(M(z\lambda_1)\varphi\) on a line (Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, JAMS 37 (2024), Theorem 2.3 (3); in the
Library as `IntertwiningMeromorphicContinuationStatement`, proved as
`intertwiningMeromorphicContinuation`). There \(e_x\) is evaluation at the adelic point \(x\),
and \(\ell\) is a functional that the pointwise values do not give directly, such as a pairing
over a Levi quotient. This module itself contains no automorphic content.

## Continuations

```lean
def HasContinuationWithPoleProfile (f : ℂ → ℂ) (cond : Prop) : Prop :=
  ∃ (σ : ℝ) (M : ℂ → ℂ), Meromorphic M ∧ (∀ z : ℂ, σ < z.re → M z = f z) ∧
    HasRightHalfPlanePoleProfile M cond

def HasContinuationWithResidue (f : ℂ → ℂ) (z₀ w : ℂ) : Prop :=
  ∃ (σ : ℝ) (M : ℂ → ℂ), Meromorphic M ∧ (∀ z : ℂ, σ < z.re → M z = f z) ∧ HasResidueAt M z₀ w
```

`HasContinuationWithPoleProfile f cond` says that \(f\) agrees on some half-plane
\(\sigma<\operatorname{Re} z\) with a function \(M\), meromorphic on \(\mathbb C\), that is
holomorphic on \(\operatorname{Re} z\ge 0\) off \(z=1\) and has at most a simple pole at \(1\),
which only occurs when `cond` holds (`HasRightHalfPlanePoleProfile`, from
`GeneralLinearResidualBlockSwapRightHalfPlanePoles`). `HasContinuationWithResidue f z₀ w` says
that \(f\) agrees on some right half-plane with a meromorphic \(M\) whose residue at \(z_0\) is
\(w\) in the sense of `HasResidueAt` (from `GeneralLinearResidualBlockSwapSelfPairResidue`):
\((z-z_0)M(z)\to w\) as \(z\to z_0\). The values of \(f\) off the half-plane play no role.

## Separating functionals span the dual

`exists_sum_eq_of_separating`: over any field \(K\), if the functionals \(e_x\) on a
finite-dimensional space \(W\) separate points (\(e_x(w)=0\) for all \(x\) implies \(w=0\)),
then every \(\ell\in W^*\) is a finite combination \(\ell=\sum_{j<m} a_j\,e_{x_j}\).

Proof: the common kernel of the span \(\Phi\) of the \(e_x\) (its `dualCoannihilator`) is
\(0\). In finite dimension \(\Phi\) is the annihilator of its common kernel
(`Subspace.dualCoannihilator_dualAnnihilator_eq`), so \(\Phi=W^*\). A finite combination is then
extracted by `Submodule.mem_span_set'`.

## Linear combinations

- `le_meromorphicOrderAt_sum`: a common lower bound \(n\) for the orders at \(x\) of finitely
  many functions meromorphic at \(x\) bounds the order of their sum (by induction, from
  `meromorphicOrderAt_add`).
- `meromorphicOrderAt_le_const_mul`: \(\operatorname{ord}_x M\le\operatorname{ord}_x(aM)\); the
  order is unchanged for \(a\neq 0\) and is \(\top\) for \(a=0\).
- `HasRightHalfPlanePoleProfile.linearCombination`: for meromorphic \(M_j\) with
  `HasRightHalfPlanePoleProfile (M j) cond`, the combination \(\sum_j a_jM_j\) has the same
  profile. Orders \(\ge 0\) off \(1\) and \(\ge -1\) at \(1\) pass to the sum. If the sum had
  negative order at \(1\) while `cond` failed, every \(M_j\) would have order \(\ge 0\) at \(1\)
  and so would the sum.
- `HasResidueAt.linearCombination`: residues \(w_j\) of \(M_j\) at \(z_0\) give the residue
  \(\sum_j a_jw_j\) of \(\sum_j a_jM_j\).
- `lt_re_of_sum_abs_lt`: \(\sum_j|\sigma_j|<\operatorname{Re} z\) implies
  \(\sigma_j<\operatorname{Re} z\) for every \(j\). This gives a common half-plane for finitely
  many continuations, with no case distinction for \(m=0\).

## The two transfer theorems

```lean
theorem HasContinuationWithPoleProfile.of_separating {W X : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (e : X → Module.Dual ℂ W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) {f : ℂ → W} {cond : Prop}
    (hx : ∀ x, HasContinuationWithPoleProfile (fun z => e x (f z)) cond)
    (ℓ : Module.Dual ℂ W) :
    HasContinuationWithPoleProfile (fun z => ℓ (f z)) cond

theorem HasContinuationWithResidue.of_separating {W X : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (e : X → Module.Dual ℂ W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) {f : ℂ → W} {z₀ : ℂ} (ρ : W)
    (hx : ∀ x, HasContinuationWithResidue (fun z => e x (f z)) z₀ (e x ρ))
    (ℓ : Module.Dual ℂ W) :
    HasContinuationWithResidue (fun z => ℓ (f z)) z₀ (ℓ ρ)
```

Proof: write \(\ell=\sum_j a_je_{x_j}\) by `exists_sum_eq_of_separating`, choose continuations
\(M_j\) of \(z\mapsto e_{x_j}(f(z))\) on \(\sigma_j<\operatorname{Re} z\), and take
\(\sum_j a_jM_j\) on \(\sum_j|\sigma_j|<\operatorname{Re} z\). It is meromorphic, agrees there
with \(\ell(f(z))=\sum_j a_je_{x_j}(f(z))\), and has the profile, respectively the residue
\(\sum_j a_je_{x_j}(\rho)=\ell(\rho)\), by the linear-combination lemmas.
