# Diagonal blocks of the induced operator on the identity component: proof

`Langlands.Endoscopy.Tempered.inducedDiagonal` proves
[`InducedDiagonalStatement`](InducedDiagonalStatement.md) in all three universe
parameters `g`, `v` and `i`, for the type exactly as stated there. It proves both
conclusions for every index $d$: the formula for the diagonal block, including the
blocks that are zero, and the trace formula on $H$. The sources and the meaning of the
hypotheses are on the statement page. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. It does not use the hypothesis that $H$ is open.

## Notation

For an index $d$ write $i_d$ = `inc d`, $p_d$ = `proj d`, $j_{d,z}$ = `j d z`,
$k_d$ = `k d`, $R_z$ = `R z` and $T_{d,z}$ = `T d z`. For a section $f$ write $f(x)$ for
its value `P.eval` or `Q.eval` at $x$; a point $h$ of $H$ is also read as a point of
$G$. Let $A$ be the paired Levi action, $F$ = `w.selfMap (π 0) (R 0) A` the full
self-map, $B_d$ the optional equivalence of the block $d$ and
$C_d$ = `diagonalSelfMap u (σ d 0) (T d 0) (B d)`.

## Step 1: sections are determined by their values on H

A section of `Q.sections (σ d 0)` is a function on $H$, so two such sections with the
same values at every point of $H$ are equal.

A section $f$ of `P.sections (π 0)` is covariant: membership in
`Representation.coindV` gives $f(ax)=\tau(a)\,f(x)$ for $a$ in the parabolic subgroup
`P.P` and $x\in G$, where $\tau$ is the twisted inflated representation of `P.P`. Every
$x\in G$ is a product $ab$ with $a\in$ `P.P` and $b\in H$, by the hypothesis $G=PH$.
Hence two sections with the same values on $H$ have the same values $\tau(a)f(b)$ at
every point of $G$, and they are equal.

## Step 2: the normalized output of an included section

Fix $d$, a section $a_0$ of `Q.sections (σ d 0)` and $h\in H$. We show

$$
(R_0\,j_{d,0}a_0)(h)=i_d\bigl((T_{d,0}a_0)(h)\bigr).
$$

By hypothesis there is a family $(a_z)$ of sections, flat for $L$, whose member at
$z=0$ is $a_0$. The family $f_z=j_{d,z}a_z$ of full sections is flat for $K$: for $x\in K$ one has
$x\in H$ because $K\le H$, and $x\in L$ because `K.subgroupOf H ≤ L`, so

$$
f_z(x)=i_d\bigl(a_z(x)\bigr)=i_d\bigl(a_0(x)\bigr)=f_0(x).
$$

Apply `weylRestriction` (the proof of `WeylRestrictionStatement`) to the
homomorphism `H.subtype` from $H$ to $G$, the points $x=b=h$, the lines `WeylLine` of
$\pi$ and of $\sigma_b$, and the projection $p_b$, for each index $b$. The hypotheses
on the representatives, on the quotient measures and on the smooth duals are those of
the statement, read with $\iota$ the inclusion of $H$. The section hypothesis is
checked at every $z$ and every $y\in H$: $f_z(yh)=i_d(a_z(yh))$ since $yh\in H$.

- For $b=d$ compare $f$ with the connected family $a$. Since $p_di_d=1$, one has
  $p_d(f_z(yh))=a_z(yh)$, and the first conclusion of `weylRestriction` gives
  $p_d\bigl((R_0f_0)(h)\bigr)=(T_{d,0}a_0)(h)$.
- For $b\ne d$ compare $f$ with the zero family of `Q.sections (σ b z)`, which is
  flat. Since $p_bi_d=0$, one has $p_b(f_z(yh))=0$, and the first conclusion gives
  $p_b\bigl((R_0f_0)(h)\bigr)=(T_{b,0}0)(h)=0$.

Now write $(R_0f_0)(h)$ with the resolution $\sum_b i_bp_b=1$ on $V$. Only the term
$b=d$ survives (`Finset.sum_eq_single`), which gives the displayed identity.

## Step 3: the diagonal blocks

Fix $d$ and a section $a_0$. By Step 1 it suffices to compare values at $h\in H$. By
the hypothesis on $k_d$, by `Lift.selfMap_eval` and by Step 2,

$$
(k_dFj_{d,0}a_0)(h)=p_d\bigl((Fj_{d,0}a_0)(h)\bigr)
=p_d\Bigl(A\bigl((R_0j_{d,0}a_0)(h)\bigr)\Bigr)
=(p_dAi_d)\bigl((T_{d,0}a_0)(h)\bigr).
$$

The hypothesis on the blocks of $A$ replaces $p_dAi_d$ by `(B d).elim 0 (·.toLinearMap)`.
If $B_d$ is `none` this is $0$, and $C_d=0$ so $(C_da_0)(h)=0$. If $B_d$ is `some b`
this is $b\bigl((T_{d,0}a_0)(h)\bigr)$, which is the value at $h$ of
`u.selfMap (σ d 0) (T d 0) b a₀` by `Lift.selfMap_eval`, that is of $C_da_0$. Hence
$k_dFj_{d,0}=C_d$.

## Step 4: the trace formula

First $\sum_d j_{d,0}k_d=1$ on `P.sections (π 0)`. By Step 1 it suffices to compare
values at $h\in H$. Evaluation at $h$ is linear, so by the hypotheses on $j_{d,0}$ and
$k_d$ and by $\sum_d i_dp_d=1$,

$$
\Bigl(\sum_d j_{d,0}k_df\Bigr)(h)=\sum_d i_d\bigl((k_df)(h)\bigr)
=\sum_d i_dp_d\bigl(f(h)\bigr)=f(h).
$$

The maps $j_{d,0}$ and $k_d$ intertwine the representations of $H$ on the connected
inductions and on the restriction of `P.ind (π 0)` to $H$. So
`BaseChange.twistedDistribution_eq_sum_diagonal`, applied to the Haar measure $\mu_H$,
this resolution of the identity and the endomorphism $F$, gives

$$
\Theta_{\mu_H}\bigl(\operatorname{Ind}\pi_0|_H,\;F\bigr)
=\sum_d\Theta_{\mu_H}\bigl(\operatorname{Ind}\sigma_{d,0},\;k_dFj_{d,0}\bigr),
$$

where $\Theta_{\mu_H}$ denotes `twistedDistribution μH`. The endomorphism $F$ may mix
the summands. Step 3 replaces each $k_dFj_{d,0}$ by $C_d$, which is the trace formula
of the statement.
