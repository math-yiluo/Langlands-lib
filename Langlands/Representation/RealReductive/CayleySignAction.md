# Compact representatives for the sign action

For a relative family \(F\), a vector \(s\in\mathbf F_2^n\), and an
ambient group element \(g\), `F.RealizesSigns s g` means that the adjoint
action fixes the common kernel of the real parts of the selected roots
in the initial Cartan, and acts on the compact direction of triple \(i\)
by \((-1)^{s_i}\). These are the spanning vectors for the iterated inverse
Cayley Cartan in `RealCartanInverseCayleyIteration`.

A coordinate vector gives precisely the `IsSingleFlip` test by passing
between the Lie algebra and the ambient associative algebra. An element of
the compact part of the initial Cartan realizes its `compactSigns` vector
by `compactSigns_adjoint`. Each realizing element has a unique sign vector
because each compact direction is nonzero.

## Replacing an ambient element by its compact factor

If \(g=k\exp W\) is the Cartan decomposition, the two adjoint actions of
\(g\) and \(k\) agree on any \(X\) for which
\(\operatorname{Ad}(g)X^\dagger=(\operatorname{Ad}(g)X)^\dagger\).
This extends the polar calculation in `CartanLeviClassGeometry` to vectors
with this compatibility. Set \(Y=\operatorname{Ad}(g)X\). In the linear
realization, \(Yg=gX\), and applying the involution to the corresponding
equation for \(X^\dagger\) gives \(g^\dagger Y=Xg^\dagger\). Thus \(X\)
commutes with \(g^\dagger g\), hence with its logarithm by `commute_logGram`.
The logarithm equals \(2W\) by `logGram_mul_exp`. Consequently the
exponential fixes \(X\) under the adjoint action.

Each selected real root kernel is dagger stable by the root triple bracket
relations (`daggerLie_rootKernel`). Thus fixing their intersection gives
the required compatibility there. Each compact direction is skew under
the involution and is sent to itself or its negative, so compatibility
holds on those directions as well. `RealizesSigns.exists_compact` follows
for the same vector of signs.
