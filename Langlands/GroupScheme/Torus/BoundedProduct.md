# Boundedness of a product of torus translations

Let a diagonalizable group with character group $M$ act on an affine scheme
with algebra $A$ over $R$. Let $I$ be a finite set of cardinality $n$, let
$C$ be a test algebra and let $B$ be a subring of $C$ satisfying
$x^n\in B\Rightarrow x\in B$. Call a point bounded if the image of every
function lies in $B$.

`BoundedProductStatement` asserts that for $g\in (\operatorname{Spec} A)(C)$
and characters $t_i\colon M\to C^\times$, boundedness of all
$t_i^n\cdot g$ implies boundedness of $(\prod_i t_i)\cdot g$. This includes
the case $n=0$, when the root assumption forces $B=C$.

This is a consequence of the weight decomposition for diagonalizable actions.
The application to the bounded translate argument for Ngô §3.4 takes the
family to consist of the Galois conjugates of a torus point over a splitting
field. Their product is its norm.
