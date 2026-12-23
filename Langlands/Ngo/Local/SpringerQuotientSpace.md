# The fppf quotient of the reduced affine Springer fibre

`SpringerQuotientSpaceStatement` isolates the free action and bounded
orbit representatives of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.4, Proposition 3.4.1 and its proof, p. 43. It gives a
sheaf formulation of this part of the argument.

Work over an algebraic closure $K$ of a finite field with a split
pinned group in good characteristic and a generically regular
semisimple disc parameter. Choose a Springer comparison and finite
type presentations of the local Picard functor and the fibre. Lift
the free component quotient of the Picard group by a homomorphism
from a finitely generated torsion-free abelian group $\Lambda$.

The reduction exists and admits a discrete action inducing the lifted
translations. For any such action the following hold.

* The action is free on every test scheme. The canonical fppf quotient
  sheaf is an algebraic space locally of finite type over $K$, with
  the reduction as a surjective étale atlas.
* Two sections of the atlas have the same image exactly when a unique
  group section over the same test translates one to the other.
* There is a compatible map from the $K$-points of the original fibre
  to the $K$-points of the quotient, with equality given by a unique
  translation by an element of $\Lambda$. Its restriction to some
  single stage is surjective.

The last assertion is about $K$-points. Projective representability of
the sheaf by a scheme is a further assertion in Proposition 3.4.1.
