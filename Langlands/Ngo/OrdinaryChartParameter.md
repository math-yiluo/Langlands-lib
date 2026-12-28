# Recognizing the ordinary parameter in a geometric chart

The ordinary comparison in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§1.9–1.11, uses the dual point $\kappa$ attached to a matching
pair. The local component group calculation after Corollary 3.9.6 uses a
geometric cameral lift. `Langlands.Ngo.OrdinaryChartParameterStatement`
is the compatibility needed to use the same point in these descriptions
and in the weighted count of §8.2.

The orbit presentation uses a separable closure $L$ of $F$. The geometric
Kottwitz map uses $K=F^{\mathrm{sep}}$. Fix any $F$-isomorphism
$e\colon L\to K$, any endoscopic geometric lift over $K$ and any ambient
lattice chart $C$ at its transfer. For a Galois-fixed character $\xi$ of
the geometric cocharacter lattice, the following are equivalent.

* `IsCompletedParameter e ξ` holds. Thus an ordinary parameter over $L$
  agrees with $\xi$ on cocharacters extended from a common finite Galois
  splitting field with embeddings related by $e$.
* For every cocharacter $y$ of the abstract datum,
  $\xi(C_{\ast} y)=\kappa(y)$.

The test uses a single chart, which can be chosen arbitrarily. The
parameter here is the point itself. Inversion enters when forming the
weight of a twist class.
