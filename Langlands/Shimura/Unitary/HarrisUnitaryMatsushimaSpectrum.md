# Matsushima's cohomology decomposition for the norm-one group

`HarrisUnitaryQuotientL2` uses a finite Borel measure on the actual left
quotient \(\Delta\backslash G^1\). Its unitary group action agrees with
right translation almost everywhere, and its smooth function embedding
uses the original pointwise functions. Each
`HarrisUnitaryMatsushimaSummand` specifies a closed irreducible invariant
subspace of this \(L^2\) representation. Its algebraic module is the
space of smooth functions whose \(L^2\) classes lie in that subspace and
whose \(K_c\)-orbits span finite-dimensional spaces. Its Lie action and
compact action are the restrictions of the ones on the full smooth
function space.

`HarrisUnitaryMatsushimaSpectrumStatement` takes \(n>1\), a finite
archimedean index set \(I\) with distinguished element \(d\), a discrete
subgroup \(\Delta\subset G^1\) with compact left quotient, and a Lie
action that differentiates smooth right translation. It asks for a
Hilbert sum of these constituents and, for every finite-dimensional coefficient
representation with differential, a complex linear equivalence from
the relative cohomology of smooth functions with those coefficients to
the algebraic direct sum of the summands' relative cohomologies. The
algebraic modules in the summands are irreducible, admissible and
unitarizable. The Lean nonvanishing implication applies the linear
equivalence and uses pointwise equality in the algebraic direct sum
to obtain one nonzero summand.

In the finite matrix model, \(G^1=U(n-1,1)\times\prod_{a\ne d}U(n)\).
The stabilizer condition at \(d\) is commutation with the distinguished
signature matrix, as shown by `harrisKInfinity_commute` and
`mem_harrisKInfinity_of_commute`. Its norm-one pullback \(K_c\) has
block-diagonal factor \(U(n-1)\times U(1)\) at \(d\) and full factor
\(U(n)\) elsewhere. It is the fixed subgroup of the Cartan involution
\(g\mapsto (g^*)^{-1}\). The Cartan decomposition identifies the group
with a product of this connected subgroup and a real vector space.
It also shows maximal compactness. A compact subgroup containing \(K_c\)
would contain the positive Hermitian factor of each of its elements,
and the powers of any nonidentity positive Hermitian factor are
unbounded. This is the connected real reductive group and maximal compact
of the comparison. Wallach, *Real Reductive Groups I*, §§2.1.1–2.1.2
and 2.1.5, gives the real reductive conventions and the decomposition
for these unitary groups.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., Chapter VII, §2 and
§§5.1–5.2, gives the comparison for the maximal compact and the Hilbert
and cohomology decompositions on the compact quotient. The Hilbert step is also available for an
actual compact left quotient with compatible measure and action as
`Langlands.QuotientIntegration.compactQuotientDiscreteDecomposition`.
In the cochain complex, a \(K_c\)-equivariant map with source
\(\bigwedge^q(\mathfrak g^1/\mathfrak k_c)\) has finite-dimensional
\(K_c\)-stable image. Borel–Wallach I.2.2 gives the passage to the
compact-finite vectors on an irreducible Hilbert constituent. The
Harish-Chandra theorems for these real reductive groups, in Wallach,
Theorems 3.4.10–3.4.11, printed pp. 85–86, give the admissible
irreducible module. The Hilbert inner product restricts to a positive
definite \(K_c\)-invariant form. Differentiating unitarity gives skewness
for the real Lie algebra, the infinitesimal unitarity condition in
Knapp–Vogan, *Cohomological Induction and Unitary Representations*,
Introduction, (0.5).
