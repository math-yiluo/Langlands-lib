# The unextended twisted GL equation at zero

`BlockModels.TwistedWhittaker` states the block form of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 1.8.1(2) (p. 27), with the block matching of
§2.4 (pp. 42–44). This file states the equation and does not prove it.

The coefficient field of the matrices is the carrier of a `PadicField`.
The automorphism $c$ is continuous, linear over the designated subfield
and satisfies $c^2=1$. This includes the identity and the nontrivial
quadratic automorphism. The pinned twist of each GL factor is
`glTwistContinuous`. All source blocks $\pi_i$ are irreducible tempered.
The permutation $w$ sends source position $i$ to target position $w(i)$.
The hypothesis `RankIso` equates the ranks and requires an isomorphism of
$\pi_i$ with the pinned twist of $\pi_{\operatorname{rev}(w(i))}$. Thus
the permuted shape is the reversed shape. No equality of the initial shape
with its reversal is imposed.

The nonzero inducing functional $\omega$ transforms under the Levi upper
unipotent by the character from $\psi$. In the permuted tensor model it is
$\omega'=\omega\circ\operatorname{tensorReindex}(\pi,w)^{-1}$. The two
`JacquetFamily` hypotheses give continued functionals $\Omega,\Omega'$
for these functionals using the same self-dual measure as in the operator.
The assertion for every `IsNormalizedValue` $R$ at zero is
\[
 (\Omega'_0\circ\operatorname{source}_{w\pi,0})(Rf)
   = (\Omega_0\circ\operatorname{source}_{\pi,0})(f)
\]
for every vector of `induced` at zero. The equivalences `source` identify
the block inductions with the section models used by `JacquetFamily`.
The permuted zero parameter is definitionally zero. The functional on the
target already accounts for the tensor permutation, so there is no further
extension map in the equality. Existence of the Jacquet families and
transport by a chosen pinned extension are separate assertions.
