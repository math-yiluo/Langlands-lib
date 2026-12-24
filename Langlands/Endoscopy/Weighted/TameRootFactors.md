# Prime root factors for invertible Weyl order

For a root datum $P$ and a field $k$, `RootFactors k P` says that each root
linear form in $\operatorname{Sym}_k(k\otimes_{\mathbb Z}X)$ is prime, and
one divides another exactly for equal or opposite roots. `RootFactors.of_unit`
proves these assertions for a finite reduced root datum with free character
lattice when the Weyl group order is invertible in $k$.

The argument adapts the linear evaluations of `Langlands.Ngo.ToralRootPrimeProof`.
Each reflection has order two. Hence if there is any root at all, two is
invertible in $k$. Pairing a root with its coroot now shows that the root
remains nonzero. Extend the resulting vector to a basis to identify its
linear form with a polynomial variable, which is prime.

For two independent roots $\alpha_i,\alpha_j$ put
$a_{ij}=\langle\alpha_i,\alpha_j^\vee\rangle$ and $m=a_{ij}a_{ji}$.
The crystallographic bound and independence give $m\in\{0,1,2,3\}$.
Then $4-m$ is nonzero in $k$. The only case needing more than the
invertibility of two is $m=1$. In that case the two Cartan integers are
both one or both minus one. Expanding the reflection formula on an arbitrary
character gives $(s_i s_j)^3=1$, while pairing $s_i s_j(\alpha_i)$ with
$\alpha_i^\vee$ shows $s_i s_j\ne 1$. Thus three divides the Weyl order.

Evaluation at $2\alpha_j^\vee-a_{ij}\alpha_i^\vee$ kills the first
linear form and takes the second to $4-m$. This rules out divisibility
for independent roots. Reducedness identifies the dependent pairs, and
opposite roots give forms differing by a sign.
