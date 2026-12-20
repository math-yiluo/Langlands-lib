# Regularity of normalized Weyl operators in the parameter

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7
(pp. 24–25), the paragraph before Proposition 1.7.2: "Recall that
\(R_P(w,\pi_\lambda,\psi_\lambda)\) is regular at \(\lambda=0\)", citing
Arthur, *The endoscopic classification of representations*, Proposition 2.3.1
(p. 83), and Mok, Proposition 3.3.1.

The normalized operator of a Weyl element \(w\colon M\to M'\) is
\(R_P(w,\pi_\lambda)=\ell(w,\pi_\lambda)\circ R_{w^{-1}P'|P}(\pi_\lambda)\) with
\(\ell(w,\pi_\lambda)=\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee_{w^{-1}P'|P},\psi_F)\,L(\tilde w)\).
The paper cites Arthur's proposition for the regularity of the same-Levi
operator \(R_{w^{-1}P'|P}(\pi_\lambda)\) at \(\lambda=0\) (§A.6, p. 151, gives
this operator as the meromorphic continuation of a normalized integral). The
scalar
\(\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee,\psi_F)\) is an entire function of
\(\lambda\), and the left translation \(L(\tilde w)\) does not depend on
\(\lambda\). The paper deduces regularity of \(R_P(w,\pi_\lambda)\) in this way.
This statement isolates that deduction.

## Statement

`NormalizedRegularityStatement.{u, v, w} : Prop` quantifies over:
- a locally compact non-archimedean group `G` and a complex vector space `V`;
- a parameter space `Λ`, which is a complex normed space (for instance
  \(\mathfrak a^*_{M,\mathbb C}\) or a complex line in it);
- a subgroup `K` of `G`, a Weyl lift `x : Lift D E` between parabolic
  decompositions;
- a family `π : Λ → Representation ℂ D.M V` of representations on the one space
  `V`;
- same-Levi families `R s : SameLeviFamily D.M (π s)` (module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`), a scalar function
  `κ : Λ → ℂ` and a point `s₀ : Λ`.

A family of sections `f : ∀ s, D.sections (π s)` is *flat* here when
`D.eval (π s) (f s) k = D.eval (π s') (f s') k` for all `s, s'` and all `k ∈ K`,
that is, when its restriction to `K` does not depend on the parameter. For `K`
with \(G=PK\) this is the compact picture of the induced representations.

The statement assumes:
- `κ` is analytic at `s₀`;
- the same-Levi operator \(R_{\tilde x^{-1}E\tilde x|D}(\pi_s)\), which is
  `R s D.toLevi x.pullback`, is regular at `s₀` on flat families. That is, for
  every flat family `f`, every `g : G` and every linear form `ℓ : V →ₗ[ℂ] ℂ`,
  the function `s ↦ ℓ ((R s D.toLevi x.pullback (f s)) (g))` is analytic at `s₀`.

It concludes that the normalized operator
`x.normalizedOperator (π s) (R s) (κ s)` \(=\kappa(s)\,L(\tilde x)\circ R_{\tilde x^{-1}E\tilde x|D}(\pi_s)\)
is regular at `s₀` in the same sense: for every flat family `f`, every `g` and
every `ℓ`, the function
`s ↦ ℓ (E.eval (x.act (π s)) (x.normalizedOperator (π s) (R s) (κ s) (f s)) g)`
is analytic at `s₀`.

## Notes

- Regularity is tested on every value of the image of every flat family, against
  every linear form on `V`. No topology on `V` is used. The statement does not
  define a meromorphic family of operators. The regularity of the same-Levi
  operators at `s₀` (in the source, Arthur's proposition at \(\lambda=0\)) is a
  hypothesis.
- With `κ(s)` equal to \(\lambda(w)^{-1}\epsilon(1/2,\pi_s,\rho^\vee,\psi_F)\) and
  `R s` Arthur's normalized same-Levi operators, the conclusion is the regularity
  of \(R_P(w,\pi_\lambda)\) at \(s_0\) recalled before Proposition 1.7.2.
- The flatness condition does not enter the deduction. It fixes the class of
  families on which regularity is tested, and the same class appears in the
  hypothesis and in the conclusion.
