# Integral forms of a real geometric cycle

This is a logarithm calculation for the two-term phase pairing in real simultaneous transfer, motivated by Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13. It uses the geometric complex of `KCharacterPresentation` and the period-one exponential of `KLogLifts`.

Let $N\subset M$ be the relations in a presentation, with involution $\tau$ on both groups. For a geometric cycle $(a,b)$, assume both $M$ and $N$ are free. Lift the phase of $a(\sigma)$ to a real form $f$ on $M$ and that of $b$ to $g$ on $N$, where $\sigma$ is complex conjugation. In additive notation the forms in `Presentation.Logs` are
$$
  \lambda=f-f\tau, \qquad \mu=f|_N+g+g\tau.
$$
Both are integral. Indeed the cocycle law at $(\sigma,\sigma)$ gives invariance of the first phase under $\tau$. The identity $a(\sigma)|_N=b^{-1}\sigma b$ gives trivial exponential for $\mu$. These are the two inputs to `logs_nonempty`.

Restriction gives $\lambda|_N=\mu-\mu\tau$ by cancellation and involutivity. Logarithms for a product can be added. `Logs.change` shows that replacing the lifts changes the forms by
$$
  (k-k\tau,\ k|_N+h+h\tau)
$$
for integral $k,h$, since two lifts of the same phase have integral difference. For the boundary of a point with phase logarithm $l$, `boundary_logs` takes $f=-l-l\tau$ and $g=l|_N$, giving zero for both integral forms.
