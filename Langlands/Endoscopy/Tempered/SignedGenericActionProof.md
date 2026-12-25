# Proof of the generic action for a signed presentation

The theorem `Langlands.Endoscopy.Tempered.signedGenericAction` proves
[`SignedGenericActionStatement`](SignedGenericActionStatement.md) in all
universe parameters `u v w i g r o a h j l k s t`, for the type exactly as
stated there. The proof uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

It combines the following results of the Library:

* `signedLeviWhittaker` (module
  `Langlands.Endoscopy.Tempered.SignedLeviWhittakerProof`): the scalar
  comparison of the paired extension and the invariance of inducing
  Whittaker functionals under the shifted operator `R.shifted`;
* `signedLeviNaturality` (module
  `Langlands.Endoscopy.Tempered.SignedLeviNaturalityProof`): the shifted
  operators are extensions natural on the connected product subgroup;
* `leviOccurrenceDescent` (module
  `Langlands.Endoscopy.Tempered.LeviOccurrenceDescentProof`): descent of a
  natural family to the connected labels, with the zero-extended trace
  identity;
* `jacquetValue_comp_map` (module
  `Langlands.Endoscopy.Tempered.ClassicalGenericActionProof`) and
  `selfMapFixesGeneric` (module
  `Langlands.Endoscopy.Tempered.SelfMapFixesGenericProof`): the open cell
  comparison of Jacquet values and the deduction of `FixesGeneric` from the
  Whittaker equation.

## Notation

Let $M$ be the full Levi `R.linear.Levi p` and $H\subseteq M$ the product
of all GL factors with the connected residual group. Write
$\iota=\mathrm{incl}_H\circ\alpha:P.M\to M$. For an occurrence $b$ of the
residual packet let $\tau_b$ be the full inducing representation on the
support class of $b$, $\sigma_b=\tau_b\circ\iota$ its restriction in the
coordinates $\alpha$, and $A_b$ the shifted operator
`R.shifted p z.toWeyl z.s₀ ε (Q.toSupport b)`.

## Step 1: the character on the image of $U_0$

The map $\iota$ is injective, so `Subgroup.equivMapOfInjective` gives an
isomorphism $e:U_0\simeq\iota(U_0)$ with $e(m)=\iota(m)$. The character
$\chi'=\chi_0\circ e^{-1}$ satisfies $\chi'(e(m))=\chi_0(m)$. The two
axis hypotheses of the statement therefore become: for every $n$ in the
GL subgroup `N (p.gl j)` there is $y\in\iota(U_0)$ equal to
$(\mathrm{mulSingle}_j\,n,1)$ with $\chi'(y)=\psi(n)$, and for every $n$
in $N_0$ there is $y\in\iota(U_0)$ equal to $(1,n)$ with
$\chi'(y)=\xi(n)$. These are the axis hypotheses of
`SignedLeviWhittakerStatement` for the subgroup $\iota(U_0)$ of $M$ and
the character $\chi'$.

## Step 2: scalar comparison and invariance on each occurrence

Fix an occurrence $b$. The support class `Q.toSupport j` is the label of
$j$, viewed in the range `Q.Support` of the labels, so
`Q.toSupport j = Q.toSupport b` implies equal labels, and the hypothesis on pairings gives
`Q.pairing j = Q.pairing b`. With the remaining hypotheses of the
statement, `signedLeviWhittaker` gives the scalar comparison
`R.ScalarAt p U z.toWeyl (mkQ z.s₀) (Q.toSupport b) (B.sign p.residual b z.s₀)`
and $\Omega\circ A_b=\Omega$ for every functional $\Omega$ in
`functionals (U₀.map ι) χ' (τ b)`.

## Step 3: natural extensions

The equality of pairings on equal labels, `ResidualComponent` and the
scalar comparisons of Step 2 are the hypotheses of `signedLeviNaturality`.
It gives extensions $A'_b$ of $\tau_b$ to the automorphism $\theta$ of
the statement, with linear maps $A_b$, which commute with every linear map
between the $\tau_b$ that intertwines their actions of $H$ (`NaturalOn`).

## Step 4: descent and the trace identity

The subgroup $H$ is open, $\nu$ maps to the restriction of $\mu$ to $H$
under $\alpha$, and $\theta(\alpha m)=\alpha(d.\mathrm{levi}\,m)$. So
`leviOccurrenceDescent` applies to $w=d.\mathrm{levi}$, the family
$\tau$ with admissibility `R.inducing_admissible`, the extensions $A'$,
the splittings $S$ and the tagged representations $\pi_c$. It gives
equivalences $E_c$ from $\pi_c\circ d.\mathrm{levi}^{-1}$, which is
`d.act (π c)`, to $\pi_c$, such that $f(E_c y)=A'_b(f y)$ for every
intertwiner $f:\pi_c\to\sigma_b$, and for every test function $f$ on
$P.M$ the twisted trace of $A'_b$ against the extension by zero of
$f\circ\alpha^{-1}$ is the sum over the splitting index of $S_b$ of the
twisted traces of $E_{\mathrm{tag}(b,i)}$. Replacing the linear map of
$A'_b$ by $A_b$ gives the first two conclusions.

## Step 5: Whittaker invariance of $E_c$ (`fixRetract`)

Given $c$, choose $(b,i)$ with $\mathrm{tag}(b,i)=c$ and an equivalence
$a$ of the $i$-th summand of $S_b$ with $\pi_c$. Put
$f=\mathrm{inc}_i\circ a^{-1}:\pi_c\to\sigma_b$ and
$q=a\circ\mathrm{proj}_i:\sigma_b\to\pi_c$; then $qf=1$ by the retraction
property of the splitting. For $\omega$ in `functionals U₀ χ₀ (π c)`, the
functional $\omega\circ q$ on $\tau_b$ lies in
`functionals (U₀.map ι) χ' (τ b)`: for $m\in U_0$,
$$
\omega(q(\tau_b(\iota m)x))=\omega(\pi_c(m)\,qx)=\chi_0(m)\,\omega(qx)
=\chi'(e(m))\,\omega(qx).
$$
By Step 2, $\omega\circ q\circ A_b=\omega\circ q$. Evaluating at $f(y)$
and using $fE_c=A_bf$ and $qf=1$ gives
$$
\omega(E_cy)=\omega(q(f(E_cy)))=\omega(q(A_b(fy)))=\omega(q(fy))=\omega(y).
$$
This is the third conclusion.

## Step 6: `FixesGeneric` for the self-maps

Fix the open cell data $Y,\chi,C$, the operators $T_c$ and the
splittings $\Delta_c$, with the closedness, embedding and kernel
hypotheses. Let $c$ be such that the $(Y,\chi)$-functionals on
`P.ind (π c)` are nontrivial. The hypothesis gives that they form a line,
that the functionals on `P.ind (d.act (π c))` form a line, the smoothness
of `d.act (π c)` composed with the projection of the parabolic, and
functionals $\omega\neq0$, $\Omega\neq0$ and $\Omega_d$ such that both
$\Omega$ and $\Omega_d$ are Jacquet values of $\omega$ and
$\Omega_d\circ T_c=\Omega$ (`d.WhittakerEquation`).

`jacquetValue_comp_map`, applied to the equivalence $E_c$ from
`d.act (π c)` to $\pi_c$, these two Jacquet values, the line condition
for `P.ind (d.act (π c))`, the open cell hypotheses, the smoothness, the invariance
$\omega\circ E_c=\omega$ of Step 5 and $\omega\neq0$, gives
$\Omega\circ P.\mathrm{map}(E_c)=\Omega_d$. The line condition for
`P.ind (π c)`, the nonzero functional $\Omega$, the Whittaker equation
and this identity are the hypotheses of `selfMapFixesGeneric`, which
proves that `d.selfMap (π c) (T c) (E c)` fixes every generic summand of
the splittings $\Delta$. This is the last conclusion.
