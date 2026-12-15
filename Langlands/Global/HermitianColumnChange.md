# Finite changes of columns for the skew-Hermitian plane

`combineColumns` forms a right linear combination $xa_1+ya_2$.
`NormalizesColumnRow` requires two coefficient columns $a,b$ to yield a
pair with first Gram row $(0,1)$, with the change diagonal if $s\ne1$.

`exists_finite_column_changes` derives a finite choice of coefficients
from the finite Gram data used in `HasFiniteColumnGram`. The algebra is
finite dimensional over the rationals and every nonzero element is a unit.
An independent pair spans the plane since its combination map is injective
by division and hence surjective over the rationals.

* For $[x,x]\ne0$ the scale is one and all three entries
  $[x,x],[x,y],[y,y]$ belong to a fixed finite set. For each realized
  triple take coefficients producing the two coordinate vectors from
  one representative. The pairing expansion `skewColumnPair_combineColumns`
  and skew symmetry imply that these coefficients give the same Gram
  matrix for every pair with this triple.
* If $[x,x]=0$, then $[x,y]\ne0$, since otherwise pairing with $x$ would
  vanish on the whole plane, forcing $x=0$. Keep $x$ and replace $y$ by
  $y[x,y]^{-1}$. These changes are diagonal and have only finitely many
  possible values.

Finally `standardColumns_correctColumn` gives the standard Gram matrix
from a normalized first row. Replace the second column $v$ by
$v+u([v,v]/2)$, where $u$ is the first column. The cross terms in its
self-pairing sum to $-[v,v]$ by skew symmetry. This last correction may
vary with the pair and is separate from the finite choice of coefficients.
