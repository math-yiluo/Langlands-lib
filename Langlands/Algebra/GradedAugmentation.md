# Graded invariant generators at an augmentation

`Langlands.Algebra.GradedAugmentationStatement` works over a field \(F\).
Let \(A=\bigoplus_{i\in\mathbb Z}A_i\) be a nonzero associative unital
\(F\)-algebra with \(A_0=F1\), vanishing in positive and sufficiently negative
degrees. A group \(G\) acts by graded algebra automorphisms \(\sigma_g\).
Let \(M=\bigoplus_{j\in\mathbb Z} M_j\) be a left \(A\)-module with compatible
\(F\)-action and representation \(\rho\) of \(G\). Assume that the \(M_j\) are
subrepresentations, each semisimple, and that
\[
 A_i M_j\subseteq M_{i+j},\qquad
 \rho_g(ax)=\sigma_g(a)\rho_g(x).
\]
Both gradings use the actual integer degrees. For example, a generator of
degree \(-1\) lowers the module degree by one. The field, algebra, module and
group have independent universes.

The assertion gives an augmentation \(\varepsilon:A\to F\) and a
subrepresentation \(E\subseteq M\). Its kernel \(J=\ker\varepsilon\) is the
sum of the strictly negative pieces of \(A\) and is nilpotent. The space
\(E\) is closed under the homogeneous projections of \(M\) and
\(M=E\oplus JM\) as vector spaces.

The assertion also describes any \(A\)-linear map \(\mu:A\otimes_F E\to M\)
with \(\mu(a\otimes x)=ax\). It intertwines the diagonal action
\(\sigma_g\otimes\rho_g|_E\) with \(\rho_g\). If \(T_k\) is the span of
pure tensors of total degree \(k\), then
\[
 \mu(T_k)=M_k\cap\operatorname{im}(\mu).
\]
These properties apply in particular when the action map is an isomorphism.
No projectivity of \(M\) or bijectivity of \(\mu\) is assumed here.

## Origin and scope

Ngô's proof of Lemma 7.4.11 splits the quotient by augmentation multiples
in graded local systems. This formulation treats the graded representation
calculation for the group acting on a fibre. The isomorphism on a free
fibre uses a separate algebraic argument about a complement to \(JM\).
The comparison of local systems with monodromy representations and the
passage back to sheaves are separate from this statement.

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
  111 (2010), Lemma 7.4.11 and proof, pp. 121–122.
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
