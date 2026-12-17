# Transporting the semidirect product on rational characters

`Langlands.Ngo.Nonstandard.weylMonodromy` proves
[`WeylMonodromyStatement`](WeylMonodromy.md) for any group $D$.
Write $f=\psi^*\colon X_{B,\mathbf Q}\to X_{A,\mathbf Q}$ and use the same
symbols for root datum automorphisms and their actions on rational characters.

The lemma `weightSquare_mul` composes two instances of `CompatibleSquare`.
If $s f=f t$ and $u f=f v$, then $(su)f=f(tv)$ because scalar extension
commutes with composition of the integral weight maps. The character part
of `ActsTogether` supplies the square for $a(d),b(d)$ and
`IntertwinesWeyl` supplies it for $w,e(w)$. Taking the first square also at
$d^{-1}$ and composing gives
$$
  (a(d)w a(d)^{-1})f=f(b(d)e(w)b(d)^{-1}).
$$
By [`weylAction_val`](../WeylAction.md) the two conjugates are the Weyl
actions of $d$ on $w$ and $e(w)$. Applying `IntertwinesWeyl` to the first
conjugate gives a second expression for the left side. Evaluate both at
$1\otimes y$ for each $y\in X_B$. Injectivity of $f$ and
[`characterRatMap_injective`](DenominatorProof.md) give equality of the
integral weight actions of $e(a(d)w a(d)^{-1})$ and $b(d)e(w)b(d)^{-1}$.
Then `RootPairing.Equiv.weightHom_injective` gives equality of the Weyl
elements.

This equivariance lets `SemidirectProduct.congr` combine $e$ with the
identity on $D$. Its value at $(w,d)$ is $(e(w),d)$, and these two
coordinates determine the isomorphism uniquely by extensionality.
By `weylLift_apply` the lifted actions are $w a(d)$ and $e(w)b(d)$, so
another application of `weightSquare_mul` proves their compatibility with $f$.
