# Matching modules on a principal patch

These lemmas express the two directions of finite projective patching
in a form that can be applied to sections of sheaves. Use a pushout of
commutative rings with maps $A\to B$, $A\to C$, $B\to D$ and $C\to D$.
The first two maps satisfy the
[`Patch` condition](../../CommutativeAlgebra/BeauvilleLaszlo/Patch.md).
Thus $B$ localizes $A$ at an element $t$ regular both in $A$ and in $C$,
and $A$ and $C$ have the same quotient by $t$ via the given maps.

## From the ring diagram to dual bases

The lemma `square` verifies the hypotheses of `Patching.Square` from the
[compatible dual basis argument](../../CommutativeAlgebra/BeauvilleLaszlo/Proof.md).
The pushout identifies $D$ as a localization of $C$ at $t$. This gives
denominator clearing, and regularity gives injectivity of both localization
maps. `Patch.pullback` gives the lifting of compatible scalars.
To approximate $c\in C$ modulo $t^{n+1}$, lift its residue to $a\in A$,
write $c-a=td$ in $C$, and approximate $d$ modulo $t^n$ by $b\in A$.
Then $a+tb$ works. The induction starts at $n=0$ with approximation
modulo the unit ideal.

## Maps on sections

For $A\to B$ and a function $a\colon M\to X$, `Extends` means there is a
$B$-linear isomorphism $B\otimes_A M\simeq X$ taking $1\otimes m$ to
$a(m)$. Postcomposition with a linear isomorphism preserves this property.
A linear map between two such realizations that respects the given maps
out of $M$ is bijective, since after composition with the first tensor
isomorphism it agrees with the second on all $1\otimes m$.

For maps $a,b$ from $M$ to $X,Y$ and $c,d$ from $X,Y$ to $Z$, `Pairs`
means that $m\mapsto(a(m),b(m))$ identifies $M$ with all pairs
$(x,y)$ satisfying $c(x)=d(y)$. Suppose $c,d$ exhibit extension of
scalars to $D$. Composing one tensor isomorphism with the inverse of
the other identifies this equality with the matching condition on
the tensor products.

* In `pairs_effective`, $X,Y$ are finite projective over $B,C$, and
  $a,b$ are additive and semilinear. Given `Pairs`, restrict scalars
  to $A$ and apply `Square.matchingPairs`. It makes $M$ finite
  projective and identifies the two scalar extensions via $a,b$.
* In `pairs_of_extensions`, $M$ is finite projective over $A$, all
  four arrows exhibit extension of scalars, and the square of functions
  commutes. Transport the comparison over $D$ through the base changes
  of the isomorphisms for $a,b$. Commutativity makes the two images of
  each $m$ match. `Square.uniqueMatch` gives `Pairs` after transport back.
