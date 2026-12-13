# Extension across the adjoint nilpotent set

Let $L$ be a finite-dimensional real Lie algebra with nondegenerate Killing
form on the quotient by its center. Write $S=[L,L]$ and let $P$ project onto
$S$ along the center. For the two theorems below, assume $S$ is nonzero and
has nondegenerate Killing form, and $B$ is a nondegenerate symmetric invariant
bilinear form on $L$. Work on an arbitrary open subset of $L$.

`raisedQuadraticDefect` is the composite $R(\Box_B-z)$ acting on distributions,
where $R$ multiplies by $-B(Px,x)/4$ and $z$ is a complex scalar.
`realNilpotentDistribution_eq_zero_of_raisedQuadraticDefect` proves that this
operator has trivial kernel on distributions invariant under the adjoint
fields and supported in the adjoint nilpotent set within the domain.

Indeed, if such a distribution has a support point in the domain, take one
where $\operatorname{ad}x$ has maximal rank. Use the space of invariant
distributions supported on the nilpotent set up to that rank, modulo local
vanishing on the neighborhood supplied by the Euler annihilation theorem.
Write $H$ for the derived Euler action shifted by $\dim S/2$. Every vector
in this quotient has a monic annihilator for $H$ with roots of negative real
part. Write $\Box_B=F+C$ for its derived and central terms. The quadratic
level identities give $[H,R]=2R$ and $[R,F]=H$, with $[H,F]=-2F$ and
$[H,C-z]=0$ from the splitting. All these actions preserve the two subspaces.
Injectivity of raising after perturbed lowering on the quotient now forces
local vanishing, contradicting the choice of support point.

`eq_ofFun_of_dsupport_sub_nilpotent` applies this result to an invariant
quadratic eigendistribution $D$ of eigenvalue $z$ and the invariant distribution
$W$ of a locally integrable complex density relative to additive Haar measure.
If $D-W$ has only adjoint-nilpotent support in the domain, then $D=W$.
Indeed $(\Box_B-z)W=-(\Box_B-z)(D-W)$ vanishes off the derived cone by
locality. This cone is null, so the quadratic cutoff theorem yields
$R(\Box_B-z)W=0$. Hence $D-W$ lies in the kernel just proved trivial.
