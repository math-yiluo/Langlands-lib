# The joint Levi eigenspace on untwisted nilradical homology

This internal construction concerns the comparison of Harish-Chandra
summands in Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.15, printed pp. 420–421.

`infinitesimalEigenspace X ψ` is the simultaneous eigenspace in a pair
module $X$ on which every element $a$ of the enveloping center acts by
$\psi(a)$. For a group of inner type each such operator intertwines both
pair actions. Thus the eigenspace is stable and inherits a pair module
structure `infinitesimalSubmodule`. The inclusion intertwines the enveloping
actions, so the inherited action has the specified infinitesimal character.

For a theta-stable parabolic $Q$ assume inner type, a specified infinitesimal
character on $X$, and character $\chi$ on the inducing Levi module $W$.
Suppose the right adjoint complex of an injective resolution of the twisted
input is exact below $n$ with cohomology $Y$ at $n$. If there is a nonzero
pair map $X\to Y$, `first_nilHomology_submodule` gives at least one of the
following conclusions.

* In some degree $m<n$ a nonzero Levi pair module of character $\chi$ embeds
  in the nilradical homology of $X$ restricted to the Levi and twisted by
  the inverse full nilradical determinant.
* There is a nonzero parabolic pair map to `Q.standardInput W` from degree
  $n$ nilradical homology of $X$.

Apply `first_nilHomology_alternative` with `Q.inputCharacter χ` using
`standardInput_character`. In its lower-degree case the nonzero eigenvector
has character $\chi$ after untwisting. The Levi inherits inner type, so the
joint eigenspace construction gives the required embedding.
