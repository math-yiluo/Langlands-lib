# The symplectic packet quotient

`Langlands.Endoscopy.Packet.spComparison` proves `SpComparisonStatement`
from [Comparison](Comparison.md). It compares the finite presentations
in [Occurrence](Occurrence.md) by linear algebra over $k=\mathbf F_2$.

Fix a good family `F` on a finite index type $\iota$. Write $A=k^\iota$,
$d=\mathrm{det}$, $A^+=\ker d$, and $z$ for the all-ones vector. Assume
$d(z)=1$. The pair relations span $A^0\subseteq A^+$ because isomorphic
occurrences $i,j$ have equal dimension, so the two weights in
$d(e_i+e_j)$ cancel. Put $R=A^0+kz$.

The map `F.spMap` sends the class of $x\in A^+$ in $A^+/A^0$ to its
class in $A/R$. Lean uses the inverse image of $A^0$ under the inclusion
of $A^+$ for the first denominator. The proof uses quotient induction on
each side to work with representatives.

* **Injectivity.** If the image vanishes, write $x=r+az$ with $r\in A^0$
  and $a\in k$. Applying $d$ gives $0=0+a$, so $x=r$. Thus the original
  class vanishes too.
* **Surjectivity.** For any representative $x\in A$ take
  $y=x+d(x)z$. Then $d(y)=d(x)+d(x)=0$, and $y-x=d(x)z\in R$.
  Hence the class of $y$ in $A^+/A^0$ maps to the class of $x$ in $A/R$.

`LinearEquiv.ofBijective` equips `F.spMap` with the equivalence structure,
so the required equality of values holds by definition.
