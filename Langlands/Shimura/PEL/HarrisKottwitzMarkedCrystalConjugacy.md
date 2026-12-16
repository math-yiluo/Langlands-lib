# Twisted conjugacy from paired crystalline frames

Consider two paired frames on the same abelian scheme with the same algebra action and virtual Frobenius. The two twisted entries $\delta,\delta'$ can differ. Suppose their forms satisfy $\mu=s\mu'$ for a rational unit $s$ and each triple satisfies the norm matching condition. Then `PairedFrame.twisted_of_matching` proves twisted conjugacy of the entries in the similitude group.

## The transition map

The rotation lemma `PairedFrame.exists_embedding` allows both frames to use the unramified embedding $\iota$ of the coefficient field $J$. By `SpanningFrame.mem_range` the two images are cut out by the same period equation, since only the Frobenius on the Dieudonné module, the virtual Frobenius and the period occur there. `PairedFrame.periodTransition` identifies the two coordinate spaces through that common image. The action equations make this transition left linear over the underlying algebra, so `VirtualForms.exists_right_unit` expresses it as right multiplication by a unit $u$. Applying the one-step Frobenius equations and using surjectivity of rational Frobenius gives

$$\Phi_{\delta'}(xu)=\Phi_\delta(x)u.$$

## The multiplier

By `framePairing_smul`, the two pairing equations imply
$\iota(H(xu,yu))=c\,\iota(H(x,y))$, where $c$ is the first frame scale divided by $s$ times the second frame scale. Choose $z$ with $H(1,z)\ne0$ by nondegeneracy. The quotient $H(u,zu)/H(1,z)$ belongs to $J$ and maps to $c$. Injectivity of the embedding and the adjoint rule for $H$ now give the similitude identity for $u$. Evaluating the Frobenius relation at $1$ yields $\sigma(u)\delta'^{-1}=\delta^{-1}u$ on units. `MarkedFixedPoint.point_ext` promotes this identity to the group, giving $u^{-1}\delta\sigma(u)=\delta'$.
