# The inverse function theorem on an exponential conjugacy orbit

`Langlands.Endoscopy.Tempered.exponentialOrbit` proves `ExponentialOrbitStatement`.

Lift a basis of $V$ through $y\mapsto [j(x),i(y)]$ and extend the lifts linearly to $t:V\to P$. This map is continuous by finite dimensionality. Set $u=i\circ t$. At zero the map
$$
c(v)=\exp(-u(v))j(x)\exp(u(v))
$$
has strict derivative $v\mapsto j(x)u(v)-u(v)j(x)=j(v)$. This follows by the product rule, the strict derivative of the exponential at zero, and the lift identities on the basis.

Compose $c$ with a left inverse of $j$ to define $f:V\to V$. Near zero the containment hypothesis gives $f(v)\in s$ and $j(f(v))=c(v)$. In particular $f(0)=x$. Since $j$ is a topological embedding, $f$ is continuous at zero and the strict derivative of the composite yields strict derivative $1_V$ for $f$. The finite-dimensional space $V$ is complete, so the inverse function theorem sends the neighborhood filter at zero under $f$ to the neighborhood filter at $x$. Thus $s$ contains a neighborhood of $x$.
