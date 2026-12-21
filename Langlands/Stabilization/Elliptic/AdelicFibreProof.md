# The localization fibre of a rational conjugacy class

`Langlands.Stabilization.Elliptic.adelicFibre` proves
[`AdelicFibreStatement`](AdelicFibre.md). Let $F$ be a number field with
adele ring $\mathbb A$, let $G$ be a separated quasi-compact group scheme
over $F$, and let $x$ be a rational section of geometric class $z$. Suppose
$i\colon I\to G$ represents the full centralizer of $x$, with $I$ smooth
and geometrically connected. The theorem gives a bijection

$$
  \{c\in\mathrm{RationalClasses}(z)\mid
    \mathrm{localize}(c)=\mathrm{localize}([x])\}
  \simeq \ker[\ker^1(F,I)\longrightarrow\ker^1(F,G)].
$$

## Comparing the two descriptions of a class

Write $y_A$ for `extendSection` applied to a rational section $y$ over an
$F$-algebra $A$. Two elements of `AdelicClasses` are equal exactly when
their underlying adelic classes agree (`Subtype.ext_iff`). Thus the fibre
can be written as a single subtype of all rational conjugacy classes.
For a class $[y]$, its two defining conditions are

$$
  [y_{\bar F}]=z,\qquad [y_{\mathbb A}]=[x_{\mathbb A}].
$$

* Since $[x_{\bar F}]=z$, the first equality says that some
  $g\in G(\bar F)$ satisfies $g y_{\bar F} g^{-1}=x_{\bar F}$.
  The cover convention in `IsConjOnCover` reads
  $y_{\bar F}=g^{-1}x_{\bar F}g$. The lemma `isConjOnCover_iff_class_eq`
  reduces both equations to $g y_{\bar F}=x_{\bar F}g$ using the same $g$.
* Reversing the second equality and applying
  `ConjClasses.mk_eq_mk_iff_isConj` gives `IsConjAdelic x y` directly.

`Equiv.subtypeQuotientEquivQuotientSubtype` now identifies the fibre with
`AdelicallyConjugateClasses x`. It takes the class of $y$ to the class of
$y$ equipped with the two conjugacy proofs. The inverse forgets these
proofs. The equivalence works because the relation on the restricted
sections is exactly rational conjugacy of the underlying sections.

Finally, the proof composes with
[`adelicallyConjugateClassesEquivRelativeHasseKernel`](../../Shimura/PEL/HarrisKottwitzAdelicConjugateClasses.md).
This is where the geometric hypotheses on $G$ and $I$ enter. The relative
kernel is the fibre over the distinguished point of $\ker^1(F,G)$.

## Relation to Kottwitz's count

In R. E. Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§9.6, p. 394, the inner sum of (9.6.1) runs over rational classes in a
geometric class. Equation (9.6.2) counts those adelically conjugate to a
fixed rational representative. The full centralizer there is connected.
The bijection above gives the set underlying that count and requires
neither a finiteness assertion nor the dual description in (9.6.3).
