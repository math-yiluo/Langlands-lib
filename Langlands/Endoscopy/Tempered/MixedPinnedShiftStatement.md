# The corrected representative in the full even orthogonal group

`MixedPinnedShiftStatement` treats the full even orthogonal block Levi, including a residual binary plane. It relates the pinned lifting of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.7, p. 24, to the choice of component in Appendix D.2 and Remark D.2.2, pp. 181–182. This is a consequence of the matrix action underlying `MixedPinnedLiftStatement`, the reflection identity of `Even.FullLevi.stableProduct` and the type D multiplication formula for the last sign change.

Fix a flag in dimension $2m+2$ with no wing or with last cut $m$, and choose split coordinates by a square root of the discriminant. Use ambient and residual group isomorphisms $\gamma$ and $i$ to the full matrix groups, the GL chart $\alpha$ and a width-preserving matching $\rho$ of endpoints with slots. Assume that the parabolic section in these coordinates is the canonical full Levi product `Even.FullLevi.stableProduct`. This equation is imposed on all GL and residual entries.

For every signed permutation $D$ of equal-width slots there is one lift $w$ acting on the GL product by the signed permutation with the pinned inverse transpose, and fixing the whole residual factor. Use this same $w$ for both $z\in\mathbf Z/2$. Write $\delta$ for the identity if $z=0$, and otherwise for the residual reflection in the coordinates $i$. Set $l=P.\mathrm{lift}(1,\delta)$ in the ambient group. Then

* $\delta^2=1$ and $t=l\,w.\mathrm{rep}=w.\mathrm{rep}\,l$.
* $\gamma(t)$ belongs to the special group exactly when $D.\mathrm{parity}+z=0$.
* For every ambient element $y$, one has $y=t$ exactly when the matrix of $\gamma(y)$ in the chosen split frame is the pinned matrix of an axis permutation corresponding to `relabel ρ h D` and residual sign $z$.

Thus the left correction of the lift also gives the right product with the reflection when $z$ is nonzero. Uniqueness is for the specified pinned matrix condition. The component test concerns the representative. Relating $z$ to the dual component of a packet and comparing the normalized operators require further data. An essential split wing, whose final block includes the last pair of axes, has no residual reflection in its Levi and is outside this block statement.
