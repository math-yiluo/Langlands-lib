# The product of Weil constants of a rational pairing

Let \(k\) be a totally complex number field. Fix a nontrivial continuous
unitary additive character \(\psi\) of \(\mathbb A_k/k\), viewed as a
character of \(\mathbb A_k\). Write \(\psi_v\) for its
[local component](../../Global/RankinSelberg/SchwartzBruhatProof/Duality.md)
at a finite place \(v\). Let \(B\) be a nonsingular symmetric bilinear form
on a finite-dimensional \(k\)-space \(V\).

`RationalWeilStatement` gives one orthogonal basis \((b_i)\) of \(V\)
with the following properties. Put
\[
 c_v=\prod_i\gamma\big(x\mapsto\psi_v(B(b_i,b_i)x^2/2)\big),
 \qquad x\in k_v.
\]
Then \(|c_v|=1\) for every finite \(v\). On any \(k_v\)-space \(E\)
with its module topology, consider a linear isomorphism
\(e:k_v\otimes_k V\to E\) and a bilinear form \(C\) satisfying
\[
 C(e(1\otimes x),e(1\otimes y))=B(x,y)\qquad (x,y\in V),
\]
using the embedding \(k\to k_v\) on the right. The function
\(z\mapsto\psi_v(C(z,z)/2)\) on \(E\) is a character of second degree
and its Weil index is \(c_v\). In particular this uses the phase of
[`Kernel.gamma`](../LieKernel/Comparison.md) when the pairing and character
on the local Lie algebra are obtained in this way.

There is a finite set \(S\) of finite places such that \(c_v=1\) off \(S\)
and \(\prod_{v\in T} c_v=1\) for every finite set \(T\supseteq S\) of
finite places. The same set works for every choice of local realizations.

This linear algebra formulation isolates the product calculation
of Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§1.1, p. 154, §10.5, p. 216 and §10.11, p. 229. Constructing invariant
forms on the groups and identifying their scalar extensions with the
local pairings are separate problems.
