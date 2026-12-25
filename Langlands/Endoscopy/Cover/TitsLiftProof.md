# Proof of the Tits lift and factor set formulas

`titsLift` proves `TitsLiftStatement`, the matrix calculation for (3.1.1)
and the cocycle preceding (3.1.3) of Kaletha, *Covers of reductive groups
and functoriality*.

Suppose two elements $(a,\sigma)$ and $(g,\sigma)$ of $A$ have the same
action on the torus. Then $(g^{-1}a,1)$ lies in $A$ and commutes with
the torus. By `IsDualSplitting.centralizer_le`, $g^{-1}a=j(t)$ for some
$t$. Transporting $t$ by the common action gives the left multiplier
relating $a$ and $g$. Right cancellation and injectivity of $j$ give
uniqueness.

Each simple Tits representative lies in the kernel in $A$ by the
three-factor formula in terms of root homomorphisms. Induction on the
list of simple representatives puts their product in the kernel and
then $(m_\sigma,\sigma)$ in $A$ by multiplication by the ambient section.
The induction simultaneously tracks the value of a homomorphism $C$
which agrees with the matrix projection on these generators. For
membership alone use the projection itself.

`IsGaloisWeylTwist` supplies the torus action, and `IsDualGroupData.galois`
gives an element of $B$ inducing the same action. Comparison gives
membership in $B$ since $B$ contains the common torus. Comparing
$m_\sigma m_\tau$ to $m_{\sigma\tau}$ now gives the unique factor
$z(\sigma,\tau)$. Associativity and the action on the torus imply
$$
z(\sigma,\tau)z(\sigma\tau,r)
  ={}^\sigma z(\tau,r) z(\sigma,\tau r).
$$
Evaluation on cocharacters gives the defining equation of
`cocycleSubgroup`. The identity at $1$ follows from $m_1=1$.
The function $j\circ z$ is locally constant because it is the product
of the functions $m_\sigma$, $m_\tau$ and $m_{\sigma\tau}^{-1}$.
Composition with a left inverse of $j$ gives local constancy of $z$.

Finally take $C$ from `HasTitsInversion`. Applying $C$ to the factor
equation in $A$ replaces $j(z(\sigma,\tau))$ by its inverse, with the
three other matrix terms unchanged by the induction. Cancellation and
injectivity of $j$ give $z(\sigma,\tau)=z(\sigma,\tau)^{-1}$.
