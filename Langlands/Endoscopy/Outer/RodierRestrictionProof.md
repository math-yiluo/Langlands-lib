# Eventual restriction to the compact character space

`Langlands.Endoscopy.Outer.rodierRestriction` proves
`Langlands.Endoscopy.Outer.RodierRestrictionStatement`. The proof develops
its compact averaging argument using the module
`Langlands.Representation.Jacquet.CharacterAveraging` and
`Whittaker.functionalsLocalizationDualEquiv`. It assumes a
`RodierFiltration` and a smooth complex representation $\pi$ with
finite-dimensional Whittaker space.

Write $H_n=t_n K_n t_n^{-1}$ and
$\lambda_n(t_n k t_n^{-1})=\eta_n(k)$. Let $T_n$ be the space of vectors
transforming by $\lambda_n$ on $H_n$. By `atCharacter_translate`,
$T_n=\pi(t_n)S_n$. Let $q\colon V\to Q$ be the quotient by the span of
$\pi(u)v-\chi(u)v$ for $u\in U$. We prove eventual bijectivity of

$$
  f_n\colon S_n\longrightarrow Q,\qquad v\longmapsto q(\pi(t_n)v).
$$

## The two projections

Let $A_n$ be the average over $P_n$ for the twisted action
$u\mapsto\chi(u)^{-1}\pi(u)$, and let $E_n$ be the analogous average
for $(H_n,\lambda_n)$. The definition `projector` implements $E_n$ by
precomposing $\pi$ with conjugation by $t_n$ and averaging over the whole
compact group $K_n$. Preimages of open stabilizers under conjugation give
smoothness of this action. The open character kernels ensure smoothness
after twisting. Each average is the arithmetic mean of a finite orbit.

Take all indices large enough that the factorization, character and
separation hypotheses hold. A vector in $T_n$ transforms by $\chi$ on
$P_n$ and is fixed by $B_n$. Conversely, if $v$ is fixed by $B_n$, then
$A_n v=E_n v\in T_n$ (`eventually_project`). Indeed, each twisted
$P_n$-translate occurs in the twisted $H_n$-orbit. For the other inclusion,
write $h=ub$ with $u\in P_n$, $b\in B_n$ and $\lambda_n(h)=\chi(u)$.
Then $\lambda_n(h)^{-1}\pi(h)v=\chi(u)^{-1}\pi(u)v$.

## Injectivity into coinvariants

Suppose $v\in T_n$ and $u\in P_{n+1}\setminus P_n$. Choose $h,h'\in H_n$
with $hu=uh'$ and $\lambda_n(h)\ne\lambda_n(h')$. Since
$E_n\pi(h)=\lambda_n(h)E_n$, we have

$$
  \lambda_n(h)E_n\pi(u)v
    = E_n\pi(hu)v = E_n\pi(uh')v = \lambda_n(h')E_n\pi(u)v.
$$

Thus $E_n$ kills this translate and its scalar multiples. Every twisted
translate by $P_n$ equals $v$, which $E_n$ fixes. In the sum over the
**distinct** twisted $P_{n+1}$-orbit points only the term $v$ survives
projection. Hence $A_{n+1}v=0$ implies $v=0$ (`eventually_detect`).

For $m\ge n$, the vector $A_m v$ belongs to $T_m$ and its vanishing
implies $v=0$. The induction starts with $A_n v=v$. For the step,
$B_{m+1}\subseteq B_m$ fixes $A_m v$, so the orbit comparison and the
preceding detection argument apply to $A_{m+1}A_m v$. This is $A_{m+1}v$
because $A_{m+1}$ is unchanged by each twisted $P_m$-translate
(`average_absorbs`). If $q(v)=0$, then `eventually_characterAverage_eq_zero`
gives $A_m v=0$ for all sufficiently large $m$, using the exhaustion of
$U$. This proves injectivity of $q$ on $T_n$ and hence of $f_n$.

## Surjectivity and duality

Given $q(v)\in Q$, smoothness supplies an open subgroup fixing $v$.
Contraction places $B_n$ in it eventually. Then $A_n v\in T_n$ and
$q(A_n v)=q(v)$ by `sub_characterAverage_mem`. Translating $A_n v$ back
by $\pi(t_n^{-1})$ gives a preimage under $f_n$ at each such index.

The Whittaker space identifies with the algebraic dual $Q^*$ via
`functionalsLocalizationDualEquiv`. Thus $Q^*$ and $Q^{**}$ are finite
dimensional. Injectivity of evaluation into $Q^{**}$ gives finite
dimensionality of $Q$. Applying the preceding argument to a finite
spanning set gives one threshold for surjectivity, also when $Q=0$.

Finally the dual of the resulting equivalence $f_n$ carries the functional
induced by $\ell$ on $Q$ to $v\mapsto\ell(\pi(t_n)v)$ on $S_n$.
This composite is the specified restriction map.
