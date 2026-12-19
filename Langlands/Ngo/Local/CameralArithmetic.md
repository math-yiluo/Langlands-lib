# Arithmetic actions on the branch field

`Langlands.Ngo.Local.CameralArithmeticStatement` gives the arithmetic
input for `CameralLoopActionStatement` and `PicardComponentNaturalityStatement`
at the splitting field of a cameral point. It is a consequence of the
monodromy description in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§3.7.3 and 3.9, for the Frobenius comparison in §8.2.4.

Let \(I\) be the absolute Galois group of \(K((t))\), identified with a
normal subgroup of \(\Gamma\). In the geometric application \(K\) is
algebraically closed. Let \(\pi:I\to W\) be the monodromy map, and
assume that the fixed field \(L\) of its kernel in the separable closure
is Galois over \(K((t))\). Suppose \(\Gamma\) acts by field automorphisms
on the separable closure and by automorphisms \(A\) of the root datum.
On \(I\) these actions must be the given field action and \(\pi\).

There is a unique pair consisting of the restricted field action on
\(L\) and the cocharacter representation given by the coweight map of
\(A(\gamma)^{-1}\). On \(I\) these are `branchGalois` and `cocharacterRep`.
Local constancy of \(A\) implies local constancy of cocharacter orbits.

Write \(\phi_\gamma\) for the action on \(L\), and \(b_\gamma\) for
the weight map of \(A(\gamma)^{-1}\). If the action of \(\gamma\)
on the closure is compatible with a coefficient map on the disc,
so is \(\phi_\gamma\). For \(i'\in I\), the same element
\(i=\gamma^{-1}i'\gamma\) gives both relations
\[
  \phi_\gamma\theta_i=\theta_{i'}\phi_\gamma,\qquad
  b_\gamma\alpha_{i'}=\alpha_i b_\gamma,
\]
where \(\theta\) acts on \(L\) and \(\alpha\) on characters. The map
\(b_\gamma\) is bijective, preserves the root span and is adjoint to
the action of \(\gamma\) on cocharacters.
