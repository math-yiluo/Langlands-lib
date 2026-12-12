# The prescribed unitary character lift in rank one

`KPRankOneLiftExistenceStatement` is `KPSquareIntegrableLiftExistenceStatement`
specialized to $r=1$. The field is a nonarchimedean local field of characteristic
zero containing a primitive $n$-th root of unity, with $n>0$. Use either convention
for the Hilbert pairing, the Steinberg cocycle with the prescribed symbol, its
determinant twist with integer parameter $c$, local splitting data, and a
faithful coefficient character $\epsilon$.

Let $\omega$ be a unitary character of $F^\times$. Fix a character
$\widetilde\omega$ of the cover centre restricting to $\epsilon$ and satisfying
$\widetilde\omega(s(z^n))=\omega(z)$ on scalar power lifts. Given an irreducible
essentially square-integrable complex representation of $\mathrm{GL}_1(F)$
with scalar character $\omega$, there is a genuine irreducible smooth
representation of the cover with central character $\widetilde\omega$, essentially
square-integrable modulo the centre for every Haar measure on the central
quotient, satisfying `IsKPCharacterLift` with the given linear representation.

## Proof of `kpRankOneLiftExistence`

The proof is a local deduction from the Library's Heisenberg construction,
scalar centre and power index calculations, and diagonal star formula.

1. `squareIntegrable_of_unitary_scalarCharacter` gives admissibility through
   square-integrability, and an open kernel for $\omega$. By
   `isOpen_ker_of_scalarPowerLift_compatibility` the cover character also has
   open kernel. Apply `kpRankOneGenuineDegree` to obtain the genuine smooth
   irreducible representation with the specified scalar action and degree
   $l$ satisfying $l^2=[G:Z(G)]$. Its essential square-integrability follows
   from `kpRankOne_essentiallySquareIntegrableModuloCenter`.
2. Use `steinbergKPCocycle_diagonal` and the determinant twist to verify the
   diagonal formula. Skewness and the radical description for the Hilbert
   pairing allow `kpRankOneLiftNormalization` to give $Cl=n$, with
   $C=\mathrm{kpCharacterLiftConstant}(F,1,n,c)$.
3. Every linear group element is the scalar matrix of its determinant, so
   every subspace is invariant. Irreducibility therefore gives dimension one.
   By `kpTwistedStarMap_diagonalUnits`, the corrected star of $x$ is the scalar
   power lift of $\det x$ (`kpRankOne_star`). It acts on the cover representation
   by $\omega(\det x)$. Both representations are finite-dimensional and smooth.
   `JacquetLanglands.hasCharacterValue_trace` gives the character values
   $l\omega(\det x)$ at $x^*$ and $\omega(\det t)$ at $t$ on the linear side.
4. For $t^n=x^n$ the two scalar power lifts agree. Hence $x^*/t^*=1$ and
   $\omega(\det t)=\omega(\det x)$. The Weyl discriminant is invariant under
   scalar translation, so $\Delta(t)=\Delta(x^n)$. The map
   $a\mapsto\mathrm{scalar}(a\det x)$ parametrizes this fibre injectively
   by $\mu_n(F)$. In `kpRankOne_finsum_power_fiber`, replace the double finite
   support sum by the sum over its image, of cardinality $n$. Thus the right
   side of the lift identity is $C^{-1}n\Delta(x^n)\omega(\det x)$, equal to
   the left side since $Cl=n$.
