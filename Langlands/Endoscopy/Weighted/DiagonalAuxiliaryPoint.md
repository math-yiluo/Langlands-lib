# A free auxiliary orbit over the split marked fibre

On the chart $x=1$ of a diagonal pencil, set the parameter $y$ to zero. Take $z_1=\zeta$ and $z_\sigma=1$ for every other coordinate, where $\zeta$ is the primitive $n$th root in the pencil. Each coordinate has $n$th power one as required. The resulting point is `auxiliary`.

Suppose $n>1$ and $[K:k]\ge 3$. Under the combined action of $(\tau,\xi)$ from `DiagonalOrbitJets` the coordinate at $\sigma$ becomes

$$\sigma(\xi)\begin{cases}\tau(\zeta)&\text{if }\sigma=\tau,\\1&\text{otherwise.}\end{cases}$$

If the image is the original point or the all-ones marked point, comparing a coordinate outside $\{1,\tau\}$ forces $\xi=1$. Since $\zeta\ne1$, the unique exceptional coordinate then rules out the all-ones point and forces $\tau=1$ in the stabilizer. Thus `auxiliary_free` and `marked_notMem_auxiliary` give the two orbit hypotheses of `eventually_threeJets`. This construction is derived from the coordinate formulas of `DiagonalDeck` and `DiagonalGalois`.

`nonempty_multiple` allows any positive multiple $\varphi(n)nm$ as the splitting degree for a pencil of exponent $n$ prime to the characteristic. The degree is divisible by $n$, and Euler's congruence for $|k|$ modulo $n$ gives $n\mid |K|-1$. These are the two requirements of `DiagonalPencil.nonempty`. In particular increasing $m$ makes the degree at least three independently of the size of the base field.
