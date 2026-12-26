# Two lifts to a common auxiliary L-group

Arthur, *A stable trace formula I*, pp. 82–83, compares auxiliary data by
factoring through a common extension. The admissible embedding into the
common L-group differs from the standard one by a central Weil cocycle.
`Langlands.Endoscopy.Global.AuxiliaryRatio` isolates two group calculations
for this comparison in the matrix model. The definition is internal. Its
hypotheses are motivated by the dual exact sequence of a z-extension in
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §2.2, p. 21.

Let \(D=\mathcal G'\) be an endoscopic extension over \(W\), and let
\(f:D\to A\), \(g:D\to B\) be homomorphisms into two matrix L-groups.
Write \(D_0,\widehat A,\widehat B,\widehat J\) for the kernels over \(1\)
in \(D,A,B,J\), respectively, identifying their elements with matrices.
`CompatibleLifts f g J` supplies continuous injections \(i:A\to J\),
\(j:B\to J\) over \(W\). The maps \(F=if\) and \(G=jg\) agree on \(D_0\).
For each \(z\in\widehat J\), `generate` requires a factorization
\(z=tF(h)_1\), where \(t\in Z(\widehat J)\), \(h\in D_0\), and the
subscript denotes the matrix coordinate. This gives the inclusion

\[
\widehat J\subseteq Z(\widehat J)\{F(h)_1\mid h\in D_0\}.
\]

When \(f\) preserves the Weil coordinate, \(F(D_0)\) lies in the kernel
over \(1\), so the inclusion is then an equality. The field `generate_aux`
gives a second factorization. Since \(i,j\) both preserve the Weil
coordinate, this one always gives the equality

\[
\widehat J=i(\widehat A)\bigl(j(\widehat B)\cap Z(\widehat J)\bigr).
\]

The second factorization singles out the first lift, which is the one used
for the common data. These factorizations express the parts of the dual
central product needed in the calculations. Construction of such a model
from a fibre product of group schemes is a separate issue. The structure
does not require the input maps \(f,g\) themselves to be continuous or over
\(W\). The lemmas specify when these hypotheses are used.

## Ratio

`existsUnique_ratio` uses only two continuous maps \(F,G\) over \(W\),
agreement on \(D_0\) and the first factorization. It proves there is a
unique `IsCocycle J` with \(F(x)_1=c(w)G(x)_1\) for \(x\) over \(w\).
Here a subscript \(1\) denotes the matrix coordinate.
`CompatibleLifts.ratio` applies this to the two composites for continuous
\(f,g\) over \(W\).

The proof first shows that \(r(x)=F(x)_1G(x)_1^{-1}\) is constant on
fibres by applying agreement to \(y^{-1}x\). It lies in \(\widehat J\).
For \(h\in D_0\), the equality \(r(hx)=r(x)\) shows that it commutes with
\(F(h)_1\), hence it is central by the first factorization. A continuous
homomorphic section of \(D\to W\) supplied by `EndoscopicDatum.split`
now gives \(c\) by evaluation of \(r\). Multiplication gives the cocycle
law with the action of the lift in \(G\). Any other lift acts identically
on the centre, since two lifts over the same element differ by an element
of \(\widehat J\). Evaluation on the section also proves uniqueness.

## Trivial inertia action

`CompatibleLifts.trivial_conjugation` assumes \(f,g\) are over \(W\).
Suppose \(x,y\in D\) lie over the same element, \(f(x)\) centralizes
\(\widehat A\), and \(g(y)\) centralizes \(\widehat B\). The maps \(i,j\)
transport these commutation relations to their images. On
\(j(\widehat B)\cap Z(\widehat J)\) the actions of \(G(y)\) and \(F(x)\)
coincide because both lie over the same element of \(W\). Thus \(F(x)\)
acts trivially on both factors of the second factorization and centralizes
all of \(\widehat J\). This allows independent choices of the two lifts
for an inertia element.
