# Representatives of classes with nonzero rational weight

In the rational sum of Arthur, *A stable trace formula II*, §1, (1.4),
the outer class belongs to the quotient, while the construction of the
descendant uses a lift and local conjugators. For a central extension
$q:G\to Q$, `GlobalCentralExtension.imageLevels` uses the bijection of
components to give the image of the chosen levels on each component of
$Q$. At the component $q(i)$ the result is exactly the family of images
of the levels on $G_i$.

For a class $d$ in the rational fibre, `RationalFibre.BoundedRep K d`
specifies a component $i$, a semisimple elliptic point $s$ of $G_i(F)$
bounded outside $S$, and an adelic $g$ conjugating $s$ into $K_i$ there.
The rational class of $q_i(s)$ must be $d$. Hence its localization is
the prescribed quotient class, as proved by `BoundedRep.localizes`.

Assume `InducedClassNumberStatement` and `RationalComponentRatioStatement`.
For all sufficiently large $S$ containing the infinite places, take levels
hyperspecial away from $S$ and containing the distinguished integral
subgroups almost everywhere in each component. `eventually_boundedRep`
constructs such a representative whenever the quotient weight is nonzero.
Choose the source component by surjectivity of the index map. Apply the
uniform lifting criterion of `GlobalBoundedLift` to the chosen point of
the quotient class. The lifted point is semisimple by `SemisimpleLift`.
Projecting recovers the chosen point and therefore the required class.

Conversely, `BoundedRep.weight_ne_zero` uses the rational component
statement for ellipticity and projects the given conjugator. This argument
needs no enlargement of $S$. The canonical representative of the quotient
class can differ from the projected point by rational conjugacy.
`fibreWeight_eq` proves independence of this choice for any family of
representatives by conjugation invariance.
