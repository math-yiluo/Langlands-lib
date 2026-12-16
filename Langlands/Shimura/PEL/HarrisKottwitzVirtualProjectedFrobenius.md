# Frobenius on a projected field frame

The change of coordinates `VirtualWitt.returned` preserves injectivity and range because it precomposes with right multiplication by a unit. Associativity preserves the left action law.

For a frame intertwining virtual Frobenius with the two Frobenius maps on its evaluations, `ReturnedFactors.frobenius` calculates the resulting equation on the rational field inputs. Write $w$ for the norm conjugator and $j$ for the inclusion of the field after extension of scalars. The returned frame evaluates at $j(x)w^{-1}$. For the returned Frobenius factor $u$, the equation $j(u)=\Phi(w^{-1})w$ gives
$$
j(u(1\otimes m))w^{-1}=(1\otimes m)\Phi(w^{-1})=\Phi((1\otimes m)w^{-1}).
$$
The first equality uses commutativity in the field algebra. The second uses that the coefficient automorphism fixes the rational tensor input.

For a rational abelian morphism $\pi:X\to B$, `returnedProjection` is the linear map sending $x$ to the functional on the isocrystal of $B$ given by $y\mapsto \eta(j(x)w^{-1})(\pi^*y)$. `ReturnedFactors.projected_frobenius` applies the identity above to this map. The pullback commutes with rational Frobenius by functoriality of the Dieudonné realization, so in particular the diagonal projection retains the same factor.
