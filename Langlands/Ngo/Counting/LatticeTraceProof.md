# Weighted Frobenius trace after passage to a lattice quotient

`Langlands.Ngo.Counting.latticeTrace` derives the
[lattice trace formula](LatticeTrace.md) from the
[finite-type trace formula](SchemeTrace.md). The proof applies that
formula to the action on the separated quotient and compares the two
groupoid counts, including their neutral factors.

Write \(P=G(\bar k)\), \(f=q(\bar k)\), and let \(c,d\) be the geometric
component maps of \(G,Q\). Write \(\sigma\) for geometric Frobenius and
\([p]\) for the image of \(p\) in \(P_\sigma\).

## Twists and their classes

[`latticeAction`](LatticeActionProof.md) supplies the action of \(Q\) on
\(Y\) and an equivalence \(E\) sending \((x,p)\) to \((\pi x,f(p))\).
Apply [`schemeTrace`](SchemeTraceProof.md) to this action. Its finiteness conclusion
passes back along \(E\) to the groupoid for \(G\) on \(X\).

By `finiteFieldPoint` each geometric point of \(X\) is periodic under
Frobenius. By [`geometricStabilizer`](GeometricStabilizerProof.md) each
element fixing such a point has finite order. These are the two inputs
of [`twistedClass`](TwistedClassProof.md). It gives an invariant torsion
class \(\mathrm{cl}(x,p)\) with underlying value \([p]\), independently of
any choice of character. For each extension \(\chi\) of \(\kappa\), it also
gives Frobenius invariance of \(p\mapsto\chi([p])\) and identifies the
corresponding weight with `classWeight cl κ`.

## Character descent

The [group comparison](LatticeGroupProof.md) gives a surjection \(r\)
on components with \(rc=df\) and \(\ker r=c(L(\bar k))\). For
\(g\in\ker(rc)\), choose \(l\in L(\bar k)\) with \(c(l)=c(g)\).
By Lang surjectivity in [`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md),
\(gl^{-1}=h(\sigma h)^{-1}\) for a neutral \(h\). Hence \([g]=[l]\)
and \(\chi([g])=1\) by the hypothesis on the lattice. The lemma `factor`
applies `MonoidHom.liftOfSurjective` to \(rc\), producing a character
\(\rho\) with \(\rho(d(f(g)))=\chi([g])\).

The lemma `descend` applies \(e_K^{-1}\) to the values of \(\rho\) to
obtain \(\xi\). Every geometric point of \(Q\) lifts through \(f\), and
`affinePointsTarget_naturality` gives \(\sigma f(g)=f(\sigma g)\).
Frobenius invariance therefore passes to \(\xi\circ d\). Applying \(e_K\)
to its values on \(f(g)\) recovers \(\chi([g])\), as required by
`IsDescendedCharacter`.

## The two factors in the trace formula

For the weight \(w\) of \(\xi\circ d\) on the quotient twists, the
object formula for \(E\) gives
\[
 e_K((E^*w)(x,p))=e_K(\xi(d(f(p))))
   =\chi([p])=\kappa(\mathrm{cl}(x,p)).
\]
`latticeAction` identifies the weighted cardinality of \(w\) with that
of \(E^*w\) over \(\overline{\mathbf Q}_\ell\). The field-map identity in
[`presentation`](../../CategoryTheory/GroupoidPresentationProof.md)
then transports the latter count through \(e_K\), with all automorphism
orders retained.

For the prefactor, `neutral_card` uses `neutralPoint` to identify
\((\ker c)^\sigma\) with \(G^0(k)\). The isomorphism \(G^0\simeq Q^0\)
from `latticeGroup` gives a bijection on rational points by
postcomposition. Thus the integer multiplying the quotient mass is
exactly \(|(\ker c)^\sigma|\). Applying \(e_K\) to the finite-type formula
and substituting these two equalities gives the desired identity with
the same restricted Frobenius operators on the character spaces of \(Y\).
