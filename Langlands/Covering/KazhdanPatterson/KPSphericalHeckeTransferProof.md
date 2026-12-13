# The spherical Hecke transfer

`kpSphericalHeckeTransfer` proves `KPSphericalHeckeTransferStatement`, the
spherical Hecke assertions of Kazhdan and Patterson, *Towards a generalized
Shimura correspondence* (1986), §3, Theorems 3.3 and 3.4.

## Identification of the cover

Skew symmetry of the chosen Hilbert pairing holds for either convention.
The hypothesis on Steinberg defects thus gives the diagonal cocycle by
`steinbergKPCocycle_diagonal` with parameter zero. Multiplying by the
determinant twist inserts precisely the factor
$H(\prod_i t_i,\prod_i u_i)^c$ required for `torusPairing H c`.

## Positive rank

The proof applies `kpSphericalPositiveTransfer` with this torus identity.
The main steps in that result and its inputs are as follows.

* A compatible genuine central character permits the prescribed functions
  on power diagonals. The commutator test against integral diagonal lifts
  forces any Cartan cell supporting a nonzero value to be a power cell up
  to the center. Normalizing the last exponent to zero gives a Cartan basis.
* The spherical eigenvalues of corresponding normalized basis functions
  agree after matching parameters. The comparison reduces to permutation
  averages by integral reduction and Bruhat decomposition. In the simple
  reflection calculation, the unit commutator on a root diagonal is the
  Hilbert pairing with its parameter. Consequently shells outside the power
  lattice contribute zero. The surviving shell identities give the same
  recursion as on the linear group. Induction on inversions and continuity
  give the comparison for all compatible parameters.
* Matching the normalized bases gives a linear bijection on the two Hecke
  spaces. Spherical eigenvalues multiply under convolution, and the linear
  spherical transform separates functions. The comparison therefore proves
  multiplicativity and commutativity on the cover. Compatibility of the
  characters on scalar powers extends the prescription to every dominant
  diagonal, including those with a nonzero last exponent.

## Rank zero

The ordinary group is trivial. Every element of the extension lies in the
kernel of projection and hence in its center. In both groups the central
map is surjective, so a Hecke function is determined by its value at the
identity. The convolution quotient has one element. Central equivariance
cancels the two character factors for any chosen coset representative,
giving $\phi\star\psi=\phi(1)\psi$.

The compatible scalar character is trivial, and the covered character is
trivial on the lifted integral subgroup. The identity coset functions with
value one therefore exist. All diagonals give that same normalization by
the empty product formula. Sending $\phi$ to $\phi(1)$ times the covered
identity function gives the required linear map, with bijectivity, spanning
and the product formulas following from the evaluation identities.
