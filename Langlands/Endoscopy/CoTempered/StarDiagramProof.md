# Applying the classical diagram at the selected column

`starDiagram` proves `StarDiagramStatement` for a fixed highly non-tempered
summand and a supplied column `C`. This is the conditional scalar criterion
of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Corollary 6.5.2, pp. 118–119, using
Lemma 6.4.3 and Theorem 6.5.1, pp. 113–114 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The four implications at the start of the statement keep the selected image,
selected standard module, classical diagram and scalar extraction results as
hypotheses.

## The image and top action

Write $i$ for `C.maps.into`, $D$ for the vertical composite, $T$ for the top
operator and $R$ for the paired operator. Apply `SelectedApplicationStatement`
to the column's Jacquet data, reordering and matching Jordan–Hölder factors.
This gives the quotient property of the standard module, nonvanishing of the
reordering on it, multiplicity one there, multiplicity zero in a complement
and transfer of multiplicity to the intermediate induction.

`C.decomp.stages` uses `C.trivial` to remove the positive-exponent operators
from the action on sections. The middle operator is the identity for even
Arthur length $b$ by `C.even`. For odd $b$, `C.odd` gives the residual
component character value $e$ (`X.residualValue`) on the included copy of
$\tau$.
Applying `SelectedStandardStatement` to these stages and the image inputs
gives `C.maps.Specialization`. Thus $\operatorname{im}(D i)$ is the marked
copy of $\pi$, and $T i=i$ for even $b$, while $T i=e\,i$ for odd $b$.

## The even projection

At even length `C.middle.even` makes the residual inclusion $\iota$ onto.
The helper `sorted_surjective` writes each middle vector as $\iota x$ and
uses $\mathrm{pr}(\iota x)=x$ to deduce $\iota\circ\mathrm{pr}=1$. For a
section $f$ of the sorted induction, take `out f` as its preimage under $i$.
The standard module equivalence cancels its inverse. At every group element
the remaining composite on values is
$(1\otimes\iota)(1\otimes\mathrm{pr})=1\otimes(\iota\circ\mathrm{pr})=1$.
This proves the surjectivity needed for the even case of the diagram theorem.
The odd case only uses the action on the selected subspace.

## The two paths and the scalar test

Unpack `StarPaths` and rewrite the nonzero packet weight using
`StarAt.inducing` to put it at the chosen inducing occurrence. Apply
`ClassicalDiagramStatement` with this weight, the specialization, the even
surjectivity and the supplied packet, reflection and analytic data.
Its `Commutes` conclusion compares the two paths on the whole sorted
induction. The Artin gamma quotient extends at zero to a nonzero scalar $c$
and the path identity is
\[
 R(D f)=c\,D(T f).
\]
In particular the scalar on the marked image is $c$ for even $b$ and $ce$
for odd $b$. Applying `StarScalarStatement` to the specialization, extension
and path identity gives `C.maps.Acts ↔ X.Equation`. For ambient character
value $a$ (`X.ambientValue`), equation (⋆) requires the quotient to extend
to $a$ in the even case and to $a/e$ in the odd case, since a character
value $e$ is nonzero. Given that equation,
the same specialization, extension and path identity supply `StarTest` for
this column. The criterion leaves the verification of (⋆) as a separate step.
