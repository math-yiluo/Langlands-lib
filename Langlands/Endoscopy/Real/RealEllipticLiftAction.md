# Reflection signs and the spin torus

`EllipticClifford.liftSign` records the row signs for the pinned
representative in `EllipticKostant.lift`. They come from multiplying the
three elementary root matrices in the paired vector representation. This
calculation connects the rank one homomorphisms of `RealEllipticRankOne`
with the torus embedding of `RealEllipticCliffordTorus`.

Fix a positive root \(a\), put \(i=\operatorname{col}(a)\) and
\(j=\operatorname{row}(a)\), and denote the paired index by a prime.
Let \(s\) exchange \(i,j\) and \(i',j'\). The sign \(\epsilon_k\) is
negative at \(j,j'\) and positive elsewhere. The vector weight \(\chi_k\)
is `axis` on a left index and its negative on a right index. Evaluating on
the coroot gives \(1,-1,-1,1\) at \(i,j,i',j'\), and zero elsewhere.
The reflection formula on cocharacters therefore gives
\(\chi_k(sv)=\chi_{s(k)}(v)\).

For \(z\in\mathbb C^\times\), the diagonal element of parameter \(z\)
times the pinned representative equals the product of the upper, lower and
upper transvections of parameters \(z,-z^{-1},z\). Computing the entries
of this product gives `reflection_entry`. On an input vector \(x\) its
output at \(k\) is
\[
 z^{\chi_k(a^\vee)}\epsilon_k x_{s(k)}.
\]
Specializing to one and cancelling the representative on the right gives
the diagonal matrix for the coroot. The signed permutation formula also
computes conjugation on every evaluated cocharacter.

Both identities lift to the spin group for nonzero \(m\). Indeed, choose a
square root of the complex parameter, apply the corresponding vector identity
there, and square the two lifts. `EllipticExponential.same_square` identifies
these squares since the kernel is central of exponent two. Multiplicativity
then gives `root_diagonal` and `root_conjugate`. On simple roots the two
identities constitute `EllipticWord.OnTorus`.
