# Detecting integral tower morphisms on Dieudonné modules

Let \(k\) be a perfect field of characteristic \(p\), with \(p\) prime.
Write \(W=W(k)\) and \(L=\operatorname{Frac}(W)\). Fix a contravariant
`DieudonneRealization` \(D\) and write \(M(G)\) for its integral module
on a \(p\)-divisible group \(G\).

`Langlands.DieudonneRealization.IntegralReflectionStatement` concerns a
rational tower morphism \(f:G\to H\). Suppose that for every \(x\in M(H)\)
there is a \(y\in M(G)\) with
\[
  D(f)(1\otimes x)=1\otimes y\quad\text{in }L\otimes_W M(G).
\]
Here \(D(f)\) denotes `D.rationalMap f`. The conclusion is that there exists
a tower morphism \(h:G\to H\) whose image under `PDivisibleGroup.RationalHom.ofHom`
is \(f\). The inclusion of integral modules in the hypothesis need only hold
in the indicated direction.

This criterion comes from the integral Hom equivalence `D.mapHom` and
faithfulness of the rational realization (`DieudonneRealization.rationalMap_injective`).
The pointwise condition lets one restrict the Frobenius-equivariant map to the
free Witt modules, where the relations \(FV=VF=p\) also force compatibility
with Verschiebung. The statement takes the realization as input and applies to
arbitrary towers over the field.
