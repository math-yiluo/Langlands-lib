# Avoiding hyperplanes over a finite field

`Langlands.Endoscopy.Weighted.finiteFieldAvoidance` proves
`FiniteFieldAvoidanceStatement` from `RegularSplitCartan`. Let $V$ be a
finite-dimensional vector space over a finite field $k$. Given nonzero
linear forms $f_j$ indexed by a finite type $I$ with $|I|<|k|$, there is
one vector on which every $f_j$ is nonzero. Forms may repeat.

The proof uses linearity to count forbidden scalar parameters. Induct on
a finite subset $S$ of $I$, starting with the zero vector for the empty
set. Suppose $f_j(x)\ne 0$ for every $j\in S$. To add an index $i$,
choose $y$ with $f_i(y)\ne 0$, which exists since $f_i$ is nonzero.
Consider the vectors $y+t x$ for $t\in k$.

Define $b(j)=-f_j(y)/f_j(x)$ on all of $I$. Lean defines division even
at zero, and the value assigned there plays no role. By
`Nat.card_le_card_of_surjective`, surjectivity of $b$ would imply
$|k|\le |I|$. Choose $t$ outside its image. For $j\in S\cup\{i\}$ we have

$$f_j(y+t x)=f_j(y)+t f_j(x).$$

If $f_j(x)\ne 0$, vanishing would force $t=b(j)$. If $f_j(x)=0$, then
$j\notin S$, so $j=i$ and the displayed value is $f_i(y)\ne 0$. This
completes the induction. Taking $S=I$ gives the required vector.
