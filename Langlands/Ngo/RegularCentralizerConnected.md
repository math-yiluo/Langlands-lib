# The centre over the characteristic base

`Langlands.Ngo.RegularCentralizerConnectedStatement` expresses the connected
centralizer conclusion of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.3, Proposition 2.3.1, p. 32, together with the centre map used in
Corollary 2.3.2.

Let \(G\) be an affine group over a field \(k\) with the adjoint action \(b\)
on the Lie scheme given by `Lie.RepresentsAdjoint`. The statement includes
triviality of the centre action. For a representative \(z:Z\to G\) of the
scheme-theoretic centre and a family \(\epsilon:C\to\mathfrak g\),
`centerToRegularCentralizer` gives the homomorphism
\(Z_C\to\epsilon^*I\). Its composite with the inclusion is \(z_C\).
Under every change of parameters \(a:T\to C\), the pullback agrees with the
centre map for the family \(\epsilon\circ a\) via the two pullback comparisons.
Taking \(C\) to be the characteristic base and \(\epsilon\) the Kostant section
gives the map to \(J=\epsilon^*I\).

Suppose \(Z\) is connected. Take \(a\) valued in any algebraically closed
extension \(K\) of \(k\) and suppose the stabilizer of \(\epsilon(a)\) has
dimension equal to rank. The pinning and `GoodCharacteristic` can be supplied
over \(k\) or after extension to \(K\). Both \(I_{\epsilon(a)}\) and the
geometric fibre of \(\epsilon^*I\) at \(a\) are connected. This applies to
every point of a regular section, and taking the identity family gives the
result for an arbitrary regular Lie point.
