# Semisimplicity of rational similitudes in the division case

`rationalMatrixEndHom` sends the rational algebra to the complex
endomorphisms of the column space at a chosen real place. It extends
scalars to \(\mathbb R\), uses the real splitting supplied by the
Harris charts, and evaluates the resulting matrices at that place.

`isSemisimple_diagonalPoints_of_division` shows that each rational
similitude has semisimple real matrix coordinates at every real place.
It applies to the actual diagonal image of the rational group and the
matrix coordinates of the Harris signature charts.

Let \(a\) be the algebra coordinate of the rational similitude.
The division assumption makes the algebra a domain, and its finite
dimension over \(\mathbb Q\) makes \(a\) integral. The minimal
polynomial of \(a\) over \(\mathbb Q\) is therefore irreducible and,
in characteristic zero, separable. The algebra homomorphism obtained
from the real splitting, evaluation at a real place, and the action
of matrices on column vectors carries the annihilating identity to
the corresponding complex endomorphism. The polynomial mapped to
\(\mathbb C\) is squarefree, so the endomorphism is semisimple.

Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §2, printed p. 658,
uses anisotropy of the derived group to obtain semisimplicity of
every rational element. The matrix argument here supplies this
condition for the stable geometric sum of §4, printed p. 660.
