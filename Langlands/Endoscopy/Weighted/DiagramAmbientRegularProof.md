# Proof of the ambient regularity test for the Lie parameter

`Langlands.Endoscopy.Weighted.diagramAmbientRegular` proves
[`DiagramAmbientRegularStatement`](DiagramAmbientRegular.md). The notation
follows that page and the pages of the diagram it uses
([`DiagramTorusMaps`](DiagramRootScale.md),
[`DiagramAmbient` and `IsDiagramSplitting`](DiagramCenters.md),
[`diagramToralPoint`](DiagramCartan.md)): $s$ is the twist
`diagramTwist T.θ` on the cocharacters $Y_D$, $\sigma$ is the permutation
`T.θ.indexEquiv` of the roots of $D$, $\pi$, $e_1$, $e_2$ are the maps of
`T`, and $g$, $e$, $h$ are the maps of `C`. For a root $\alpha$ of $D$ let
$d_\alpha$ be the least period of $\alpha$ under $\sigma$
(`Function.minimalPeriod`) and $c_\alpha$ the value
`diagramRootSign C K α`. Tensor products are over $\mathbb Z$. The helper
results are in the namespace `DiagramAmbientRegular`. Besides the statement
module, the proof imports `DiagramRootScaleProof` for
`DiagramRootCase.normFactor_pos`. Otherwise it uses only Mathlib.

## Evaluating integral forms after scalar extension

For a $\mathbb Z$-linear form $l : M \to \mathbb Z$, `evK K l` is its
$K$-linear extension $K \otimes M \to K$, defined with
`LinearMap.liftBaseChange`, so that $c \otimes m \mapsto c\,l(m)$
(`evK_tmul`). Induction on tensors (`TensorProduct.inductionOn`) gives
three rules:

- if $l(m) = n\,l'(m)$ for all $m$ with $n \in \mathbb Z$, then
  `evK K l` $= n \cdot$ `evK K l'` (`evK_scale`), and the extension of
  $0$ is $0$ (`evK_zero`);
- for $f : M \to N$, the extension of $l$ composed with $f \otimes K$ is the
  extension of $l \circ f$ (`evK_baseChange`);
- for a based datum $Q$, the toral point of $v \in K \otimes Y_Q$ evaluated
  at a character $\chi$ is the extension of the form
  $\langle \chi, \cdot \rangle$ applied to $v$ (`toral_apply`).

`evK_congr` rewrites along a pointwise equality of forms.

## The norm characters

Fix a root $\alpha$ of $D$ and put $d = d_\alpha$. Write $\alpha'$ for the
form $\langle \alpha, \cdot \rangle$ on $Y_D$ (`root'`).

The equivalence `RootPairing.Equiv.root'_coweightEquiv` for the
automorphism `T.θ` says $(\sigma\beta)'(s y) = \beta'(y)$ for every root
$\beta$. By
induction, $(\sigma^\ell \alpha)'(s^\ell y) = \alpha'(y)$
(`root'_twist_iterate`). Since $\sigma^d \alpha = \alpha$
(`Function.iterate_minimalPeriod`), this gives $\alpha'(s^d y) = \alpha'(y)$
(`root'_twist_period`). With $a_\ell = \alpha'(s^\ell y)$,
`Finset.sum_range_succ'` and `Finset.sum_range_succ` give

$$
  \sum_{\ell<d} a_{\ell+1} = \sum_{\ell \le d} a_\ell - a_0
  = \sum_{\ell<d} a_\ell + a_d - a_0 = \sum_{\ell<d} a_\ell ,
$$

so the orbit sum `diagramRootSum T.θ d α` takes the same value at $s y$ and
at $y$ (`diagramRootSum_twist`). This argument does not use $d > 0$.

`existsUnique_norm` then proves the first conjunct. Let $F$ be the orbit
sum as a $\mathbb Z$-linear form (`orbitForm`, `orbitForm_apply`). If
$\pi(x) = 0$, the field `kernel` of `DiagramTorusQuotient` gives $m > 0$
and $y$ with $m x = y - s y$. Then $m F(x) = F(y) - F(s y) = 0$, so
$F(x) = 0$ because $\mathbb Z$ is torsion free. Thus the kernel of $\pi$ lies
in that of $F$. Since $\pi$ is surjective (field `onto`),
`LinearMap.liftOfSurjective` gives a form $F'$ on $Y_{D'}$ with
$F' \circ \pi = F$. Surjectivity of the perfect pairing of $D'$
(`LinearMap.IsPerfPair.bijective_left`) gives $\chi$ with
$\langle \chi, \cdot \rangle = F'$, which is `IsDiagramNorm T α χ`. For
uniqueness, two such characters give the same form on the image of the
surjection $\pi$, hence everywhere, and injectivity of the pairing gives
equality.

## Evaluation through the splitting

For $y \in Y_G$ the cocharacter $g(y)$ is fixed by $s$ (field `fixed` of
`DiagramAmbient`), hence by every power (`g_twist_pow`). So the $d$ terms of
an orbit sum at $g(y)$ agree:

$$
  \textstyle\sum_{\ell<d} \alpha'(s^\ell g y) = d\,\alpha'(g y)
  \qquad (\texttt{diagramRootSum\_g}).
$$

For a splitting $(s_K, z)$, the hypothesis `IsDiagramSplitting` writes the
first coordinates of $(x, y)$ as $\pi_K g_K$ of the second coordinates of
$(s_K x, z y)$. Two applications of `evK_baseChange` give, for every form
$l$ on $Y_{D'}$ (`first_eval`),

$$
  l_K\bigl(\text{first}(x, y)\bigr)
    = (l \circ \pi \circ g)_K\bigl(\text{second}(s_K x, z y)\bigr).
$$

A root $\beta$ of $G$ vanishes on the connected centre
`centralLattice G`, the common kernel of the roots. So $\beta_K$ does not
see the third component $w$ of the second coordinates (`central_shift`):
expanding `diagramSecondCoordinates` and `diagramCentralSum` into their
three summands, the summand of $w$ is the extension of the zero form.

## Regularity on the barred ambient group

`second_regular` proves that $\beta_K(\text{second}(s_K x, (z y)_1, w))
\ne 0$ for every root $\beta$ of $G$ and every $w$. Suppose that it is $0$.
By `central_shift` the value is also $0$ with $w = (z y)_2$, that is, on
$\text{second}(s_K x, z y)$. By `HasDiagramCentralizerRoots C ε`, the form
$\beta'$ equals $\alpha' \circ g$ for a root $\alpha$ of $D$ having a norm
character $\chi$ with $\epsilon(\chi) = c_\alpha$. By `IsDiagramNorm` and
`diagramRootSum_g`,
$\langle \chi, \pi g y\rangle = d_\alpha\,\beta'(y)$ for all $y$. Hence
`toral_apply`, `first_eval` and `evK_scale` give $X(\chi) = d_\alpha \cdot
0 = 0$ for the first Lie point $X$. The character identity and
$\exp(0) = 1$ give $\gamma(\chi) = \epsilon(\chi) = c_\alpha$, which
contradicts `DiagramGroupRegular C γ` at $(\alpha, \chi)$. The third
conjunct of the statement follows by `toral_apply`.

## Regularity of the first Lie point

`first_regular` treats a root $\rho$ of $D'$, with index written as
`C.firstIndex a` since `firstIndex` is a bijection. Let $\alpha$ be the
root `P.ambient a` of $D$, let $v$, $m$ be the factors `secondRootFactor`
and `normFactor` of the row of $a$, and let $d =$ `P.d a`. For
$y \in Y_G$ the field `first` of `DiagramAmbient` and `diagramRootSum_g`
give $\langle \rho, \pi g y\rangle = v m\,d\,\alpha'(g y)$, and the field
`barred` gives $\beta'(y) = v\,\alpha'(g y)$ for the root $\beta$ of $G$
with index `C.barredIndex a`. So
$\langle \rho, \pi g y\rangle = m d\,\beta'(y)$, checked by `ring`.
By `first_eval` and `evK_scale`,

$$
  X(\rho) = m d \cdot \beta_K\bigl(\text{second}(s_K x, z y)\bigr).
$$

The integer $m d$ is positive by `DiagramRootCase.normFactor_pos` and the
field `positive` of the root table. It is therefore nonzero in $K$, which
has characteristic zero. The second factor is nonzero by `second_regular`
with $w = (z y)_2$.

## Regularity of the barred endoscopic point

`barred_regular` treats a root $\eta$ of $H$, with index written as
`C.secondIndex (P.matchRoot a)` since both maps are bijections. The field
`second` of `DiagramAmbient` gives
$\eta'(y) = \beta'(e(h(y)))$ for $y \in Y_H$, where $\beta$ is the root
of $G$ with index `C.barredIndex a`. Expanding `diagramBarredCoordinates` and
`diagramSecondCoordinates` with zero ambient central coordinate, each side
becomes a sum of two extended forms. The forms agree summand by summand,
by `C.second`, because $h h^{-1} = \mathrm{id}$. So the value of the
barred endoscopic point at this root equals
$\beta_K(\text{second}(s_K x, (z y)_1, 0))$, which is nonzero by
`second_regular` with $w = 0$.

`diagramAmbientRegular` assembles `existsUnique_norm`, `first_regular`,
`barred_regular` and `second_regular`.
