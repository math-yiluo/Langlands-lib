# Trace duals of roots on a compact Cartan

For a compact Cartan algebra $\mathfrak t$, `compactCartanPhase` restricts the negative regular trace pairing to $\mathfrak t$. It is symmetric and positive definite, and its pairing with the Library vector $H_\alpha$ is $\operatorname{Im}\alpha$. This choice expresses the product of imaginary parts of the positive roots as the weight in `reflectionAmplitude`.

## Reflection closure

For inner type, `isRoot_compactCartanReflectWeight` proves that reflection in any root preserves the full root set of this Cartan. In particular the root defining the reflection can be noncompact. For negative coroot evaluation, the proof uses the adjoint representation of the complex Lie algebra. The simultaneous weight space is the root space, the two operators of the root triple are nilpotent, and `compactCartanReflectWeight_mem_fullWeights_of_neg` produces the reflected weight. Involutivity ensures it is nonzero. Positive evaluation reduces to negative evaluation by negating the weight, and zero evaluation fixes it.

`isReflectionList_corootVector` applies this result to a list enumerating a positive system without repetitions. The map to trace duals is injective on roots because their real parts vanish. Proportional vectors give proportional forms by the same argument. Reducedness then leaves just a possible sign, and two positive roots cannot be opposite. Under the trace dual map the weight reflection becomes the orthogonal reflection for `compactCartanPhase`. Each reflected root belongs to the positive system up to sign, giving the required closure.

## Conditional limit

`compactCartanPhase_limit` applies `quadraticReflection_limit` under the hypotheses `QuadraticStationaryPhaseStatement` and `ReflectionGaussianStatement`. For any additive Haar measure on $\mathfrak t$, integrate the quadratic exponential at frequency $s^{-2}$ against a smooth compact amplitude multiplied by the product of the imaginary root forms. After division by $s^{\dim\mathfrak t+2m}$, with $m$ the number of positive roots, the limit as $s$ decreases to zero is a fixed nonzero constant times the iterated derivative at zero along the listed trace duals. Unfolding `directionWord` gives exactly the right fold of real derivatives along affine lines. The differentiated function can be any function agreeing with the unweighted amplitude near zero.
