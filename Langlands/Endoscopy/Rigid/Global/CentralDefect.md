# Central defect of a quotient cocycle

This module derives cochain constructions for the lower row of the
diagram after (3.18) in T. Kaletha, *Global rigid inner forms* (2018),
§3.6. `CentralQuotient` records an equivariant central exact sequence
$$
1\to A\xrightarrow{i}G\xrightarrow{q}Q\to 1
$$
with $A$ abelian. The acting group $\Gamma$ has a topology. The orbit
maps of $G$ are locally constant, as for a continuous action on a
discrete group. The application is to the geometric point sequence
for $Z\to G\to G/Z$ and the absolute Galois group.

`Lifts` means that $b:\Gamma\to G$ is locally constant and $qb$ is
a cocycle representing the specified class $x$ in continuous first
cohomology of $Q$. To obtain such a lift with $b(1)=1$, choose a
locally constant representative $z$ and a set section $s$ of $q$.
Then take $b(\sigma)=s(1)^{-1}s(z(\sigma))$.

For a normalized lift, `exists_defect` constructs a normalized locally
constant two-cocycle $c$ in $A$ with `HasDefect` equation
$$
i(c(\sigma,\tau))b(\sigma\tau)=b(\sigma){}^\sigma b(\tau).
$$
Here $\Gamma$ is a topological group. The ratio defining $i(c)$ lies
in the kernel by the cocycle law for $z$. It is locally constant since
the action is continuous for the discrete topology on $G$. Local
constancy passes through the injective inclusion by `liftKer`. To
check the two-cocycle equation, apply $i$ and multiply both sides on
the right by $b(\sigma\tau\upsilon)$. The defect equation, equivariance
and centrality then reduce the two sides to the same product of three
translated values of $b$.
