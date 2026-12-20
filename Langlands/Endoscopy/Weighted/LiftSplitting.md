# Restriction of a coset of endoscopic lifts

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 14.18 (pp. 127–128) and Lemma 16.14
(p. 154), uses elliptic lifts of a Levi parameter in the endoscopic
expansion. The conversion from the stable splitting coefficient in
(16.2.3) to the ordinary determinant in (16.2.4) involves both the
multiplicity of a pair of restrictions and the index of an intersection.
This module derives the calculation for one pair in a common commutative
group. All centres here are fixed centres.

Write $G\le A,B\le M$ for the original subgroups and $sM/G$ for the
coset of lifts. `Projects` keeps $s$ and $M$ fixed, enlarging the
denominator. `Fibre` consists of all lifts giving prescribed classes
modulo $A$ and $B$. If $AB=M$, writing the quotient of the two chosen
representatives as a product in $AB$ gives one lift. Dividing every lift
by this one identifies the fibre with the image of $A\cap B$ modulo
$G$. Thus `fibre_card` gives cardinality $n=[A\cap B:G]$, with the
usual zero convention for infinite index.

Let $A\le X$, $B\le Y$ and $G\le H\le X\cap Y$. In the application
$X,Y,H$ are induced centres and the induced Levi centre must be $XY$.
We assume $n$, $[X:A]$ and $[Y:B]$ are finite and put $m=[XY:M]$.
The modular law, the second isomorphism theorem and multiplicativity in
towers first give

$$[X:A]=[X\cap B:A\cap B][XB:AB].$$

Changing $B$ to $Y$ with $X$ fixed and multiplying gives `index_square`,

$$[X:A][Y:B]=[X\cap Y:A\cap B]m.$$

Consequently $[X\cap Y:G]=[H:G][X\cap Y:H]$ is finite. `fibre_weight`
proves both finiteness conclusions and the rational equality

$$n\frac{m}{[H:G]}\frac1{[X\cap Y:H]}
  =\frac m{[X:A]}\frac m{[Y:B]}.$$

In particular the corrected contribution per lift is constant even when
$H$ varies within the fibre. The calculation requires the specified product
and finiteness conditions. Verifying them from the relative Levi spaces is
a separate geometric step.
