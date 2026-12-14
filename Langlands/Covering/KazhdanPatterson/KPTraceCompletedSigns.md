# The finite-place sign factors in a characteristic polynomial field

Suppose $K$ is a number field and $x\in\mathrm{GL}_r(K)$ has characteristic polynomial $P$ equal to the minimal polynomial of a power basis generator $a$ of a number field $L/K$. Suppose $a$, $d=(-1)^r P(-a)/(2a)$ and the root-sum discriminant $R$ of $x$ are nonzero. Write $(\ ,\ )_w$ for the quadratic Hilbert symbol. For each finite place $v$ of $K$, `kpTraceCompletedStarSign` gives

$$
  u(x_v) = \left(\prod_{w\mid v}(a,d)_w\right)(-1,R)_v,
$$

where $u$ is `kpStarSign` and the factors on the right use `kpTraceQuadraticSign`.

This is a consequence of the root field definition in `MetaplecticStarMap` and the completed tensor comparison. `kpTraceCompletedBasis` transports the power basis to the product of the completions at $w\mid v$ via `completedTensorComparison`. The generator has coordinates given by the images of $a$. By `kpTraceTensor_minpoly` and `kpTracePowerFactors`, the normalized factors of the local polynomial are the minimal polynomials of these coordinates. `kpTraceCompletedSigns` evaluates each factor using `kpTraceRootEquiv` and `kpStarSignFactor_eq_entrySign`. Evaluation of the second entry commutes with the maps into each completion.

The tensor comparison uses adic completions. `kpTraceQuadraticSign_adic` transports the entry sign from the absolute-value completion along `adicComparison`. The final identity uses `kpStarSign_ringEquiv` for the whole matrix and the scalar extension formula for the root-sum discriminant.
