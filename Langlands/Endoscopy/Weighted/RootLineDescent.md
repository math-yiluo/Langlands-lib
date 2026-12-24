# Descent of a transverse root line

Two elementary descent steps connect a geometric root calculation to the radical representatives of `RootShell`. The field $K$ here is the separable closure of the local field $F$. Its additive valuation $\nu$ extends the normalized base valuation.

## Fixing a generator without changing its valuation

`LocalModel.Primitive.exists_fixed` applies to a primitive geometric Lie vector $x$ for a smooth model. Assume its line is Galois stable. In Galois compatible integral coordinates, choose a coordinate $x_j$ of minimal valuation. The vector is nonzero since its multiple by the inverse uniformizer cannot be integral. Thus $x_j$ is nonzero. By minimality, $s x$ for $s=x_j^{-1}$ is integral. Primitivity gives $\nu(s)\geq 0$. Integrality of $x$ gives $\nu(x_j)\geq 0$, hence both valuations vanish.

For any Galois automorphism $\sigma$, write $\sigma x=c x$. The chosen coordinate gives $\sigma(x_j)=c x_j$, so $\sigma(s)c=s$. Consequently $s x$ is fixed. This argument requires no restriction on ramification.

## Descending the adjoint displacement

For a rational root homomorphism $P$ and rational Lie vector $z$, `RootHom.GeometricAction` means that after scalar extension the inverse upper action displaces $z$ by $t d x$ for every $t\in F$, with $x$ geometric primitive and $\nu(d)\geq 1$. The root homomorphism is an input.

`transverse_of_geometric` takes the displacement $Y$ at $t=1$, already defined over $F$. The geometric extension of $\varpi^{-1}Y$ is integral by primitivity and $\nu(\varpi)=1$. Descent of the geometric lattice puts this rational vector in the model lattice. Injectivity of scalar extension gives the required formula with slope $\varpi(\varpi^{-1}Y)$ for every $t$. In particular the slope need not be decomposed into individually rational factors in the geometric calculation.
