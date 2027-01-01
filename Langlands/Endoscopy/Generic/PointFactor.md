# Pure tensors when a connected factor is trivial

The character identity ECR2 in AGIKMS, p. 22, uses a product of two
test functions. The application in Appendix D.3, pp. 183–184, motivates
the following criterion for using it on arbitrary product tests.

Fix an endoscopic split of a parameter in the packet table. Write \(X,Y\)
for the full local point groups of the two factors and \(X^+,Y^+\) for
the points in their algebraic identity components. Consider Schwartz–Bruhat
functions \(k\) on \(X\times Y\) supported in \(X^+\times Y^+\).

1. Such a function is a single tensor of two supported factor tests if
   and only if all its two by two minors vanish, that is,
   \[
   k(x,y)k(x',y')=k(x,y')k(x',y)
   \qquad (x,x'\in X,\ y,y'\in Y).
   \]
2. Every such function is a single tensor if and only if \(X^+\) or
   \(Y^+\) consists of one point.
3. In this point case `ProductECR` is equivalent to `ECR2Statement` for
   every source packet at the parameter. No orbital image condition is
   needed.

The necessity in part 2 concerns decomposability of the test functions.
It says nothing about the necessity of a point factor for extension of
the character identity. For another sufficient condition using the
image of matching, see [OrderedProduct](OrderedProduct.md).
