# A rational triple for the unipotent part of a Lie automorphism

`Specialization.jordan_triple` concerns an automorphism $A$ of a finite-dimensional Lie algebra $L$ over a field $k$ of characteristic zero. Assume that the radical is the center and that each central vector is fixed by some positive power of $A$. The result gives either semisimplicity of $A$ or a factorization

$$
A=S\exp(\operatorname{ad}e),\qquad (\operatorname{ad}e)^d=0,
$$

where $S$ is a semisimple Lie automorphism and $(h,e,f)$ is an $\mathfrak{sl}_2$-triple with $Se=e$ and $Sf=f$. The exponential is `uexp k d`, the sum in degrees strictly below $d$. All the data are over $k$.

## From a unipotent automorphism to a derivation

`Langlands.Algebra.LieAutomorphismJordan` gives the commuting multiplicative Jordan factors $S,U$. Put $D=\log U$, using `ulog` with a bound $d$ for the nilpotence of $U-1$. The finite polynomial identities in `Langlands.GroupScheme.Unipotent.NilpotentExpLog` give $D^d=0$ and $\exp D=U$. The lemma `uexp_extend` permits enlarging a truncation bound by showing the additional terms vanish.

The proof `log_derivation` uses the bracket map $B:L\otimes_k L\to L$. The endomorphisms $D\otimes 1$ and $1\otimes D$ commute and have nilpotent sum. With a common bound for the sum and $D$, the exponential of their sum is $U\otimes U$. Since $UB=B(U\otimes U)$, the finite logarithms satisfy the same intertwining relation by `log_intertwines`. Thus

$$
DB=B(D\otimes 1+1\otimes D),
$$

which gives the derivation rule on pure tensors.

## Locating the generator

For a periodic vector with period $n>0$, restrict $A$ to $\ker(A^n-1)$. The restriction is semisimple because $X^n-1$ is squarefree. Functoriality of the additive Jordan semisimple part along the inclusion gives $Sx=Ax$, so $Ux=x$. Applying this argument to each central vector shows that $D$ kills the center.

The next argument adapts the derivation and fixed-generator arguments of `Langlands.Representation.Archimedean.HarishChandraAdjointJordan`. The derivation preserves the derived algebra. By `Langlands.Algebra.ReductiveCenterDerived` and the Killing form results for the central quotient, the derived algebra is Killing and complements the center. Its derivations are inner. The direct sum decomposition then gives $D=\operatorname{ad}e$ on all of $L$ for $e$ in the derived algebra. If $e=0$, the exponential and logarithm identities give $U=1$. Otherwise, $A$ commutes with $D$ because $D$ is a polynomial in $U-1$. Hence $Ae-e$ is central and also belongs to the derived algebra. It vanishes, and the periodic-vector argument gives $Se=e$.

## Choosing the opposite vector

`Langlands.Algebra.JacobsonMorozov` supplies a triple in the derived algebra, which is then viewed in $L$. To obtain the fixed opposite vector, `fixed_projection` takes the projection $P$ onto $\ker(S-1)$ along $\operatorname{range}(S-1)$, using semisimplicity. Bracketing with a fixed vector preserves both summands and therefore commutes with $P$.

For the initial triple $(h,e,f)$ we get $[Ph,e]=2e$ and $Ph=[e,Pf]$. The lemma `exists_isSl2Triple_of_euler_mem_ad_range` produces $g$ with $(Ph,e,g)$ a triple. Now both $Ph$ and $e$ are fixed, so the bracket identities survive replacing $g$ by $Pg$. This proves `fixed_triple` and completes the factorization.
