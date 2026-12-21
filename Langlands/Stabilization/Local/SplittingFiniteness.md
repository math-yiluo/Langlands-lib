# Splitting characters and localization of twisted parameters

`SplittingFiniteness.Statement` isolates the cohomological and arithmetic
parts of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.5, printed pp. 1234–1236, especially $(*)$, (1)
and the finiteness argument after (1). The separation conclusion also
applies to the comparison in X.7.6, pp. 1236–1237.

## Parameters

Let $E/F$ be a finite Galois layer in an algebraic closure of a number
field. Use the global Weil system $S$ and let $H_E$ be the kernel of
its projection to $\operatorname{Gal}(E/F)$. For a based datum $D$ of
$M$ with pinned twist $\theta$ and a commuting Galois action $\sigma$
on the root datum in torus coordinates, `Parameter` uses classes in

$$
 H^{1,0}\left(W_F,\,
 \widehat T/\widehat T^{\widehat\theta,0}
 \xrightarrow{1-\widehat\theta} \widehat T/Z(\widehat M)\right).
$$

The complex is `TwistedTerms.terms`. We require that the restriction
$\chi_z$ of the first component to $H_E$ have values in the image
$\widehat U$ of $Z(\widehat M)$ in the first term. `sharpValue` is the
image of $(\chi_z(w),1)$ under the quotient in $(*)$.

Let $V$ be the finite part of a finite exceptional set of places of
$F$. `above E V` is the set of finite places of $E$ over $V$. Write
$q_E:H_E\to C_E$ for `WeilAbelianization.toClasses`.
For $v$ outside this set, `unramifiedOutside` requires `sharpValue`
to be trivial on every lift under $q_E$ of the class of a local unit
at $v$. This uses the idèle class normalization of unramifiedness.
The map into the idèle classes is `finiteClassInclusion`, with all
other components one.

`bounded` imposes this ramification condition and the equality
$(1-\widehat\theta)\chi_z(w)=a(w)$ in the dual torus for a single
fixed $a:H_E\to Z(\widehat M)$. In X.7.5 the common value comes from
the restriction of the cocycle for the twisting character.

## Conclusions and scope

Only finitely many $\chi_z$ occur in `bounded`. At a finite place $p$
of $F$ with a single place of $E$ above it, take any local Weil map
for $S$. Then the following hold.

* Any two parameters with equal localizations coincide or have distinct
  sharp values on a lift of a local idèle at some finite $v$ outside
  `above E V`. This conclusion uses only the central restriction
  condition, so the finite exceptional set can be enlarged freely.
* Every subset of `bounded` is finite if and only if its image under
  localization at $p$ is finite.

To pass to the elliptic relevant pairs over a strongly regular element
in X.7.5 one still needs the endoscopic parametrization, compatibility
with localization, the fixed twisting and central restriction identities,
and local finiteness. The identification with the automorphic character
of the sharp group and its ramification criterion belong to the
endoscopic comparison of I.2.7 and VII.2.1(3). The result here concerns
the two-term classes and their sharp values over the splitting field.
