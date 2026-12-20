# Galois action and coboundaries over unramified integers

Let $K$ be a nonarchimedean local field, $\Omega$ its separable closure,
$\Gamma=\operatorname{Gal}(\Omega/K)$, $I$ its inertia group, and $A$ the
integers of $\Omega^I$. For a smooth affine group scheme $G$ over the
integers of $K$ with connected special fibre, `integral_boundary` proves
that a locally constant cocycle $z\colon\Gamma\to G(A)$ trivial on $I$
has the form $z(\sigma)=a^{-1}\sigma(a)$ with $a\in G(A)$. This gives
the integral vanishing used for unramified tori in Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §5.4, p. 155.

The action `pointAction` comes from restricting each automorphism to the
inertia fixed field, then to its integers. On any one integer the action
is locally constant by openness of the stabilizer in the Krull topology.
For an affine model locally of finite type a finite set of generators of
the coordinate algebra therefore gives local constancy on points.

For a lift of arithmetic Frobenius, `restrict_arithmetic` identifies its
restriction to the inertia fixed field with the automorphism used in the
completion. Both send residues to their power by the cardinality of the
residue field of $K$, and this residue action is faithful. The inclusion
into the completion thus intertwines the Frobenius actions.

`integralGalois` combines these facts with [density of nonnegative
Frobenius powers times inertia](GaloisFrobenius.md) and [descent of
periodic points](PeriodicAffine.md). The proof of `integral_boundary`
chooses a lift by surjectivity of the residue homomorphism and applies
the [integral Lang argument](UnramifiedCocycle.md). Its conclusion uses
the original Galois action and is independent of that choice.
