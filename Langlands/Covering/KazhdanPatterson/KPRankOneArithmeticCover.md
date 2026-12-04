# The arithmetic Kazhdan–Patterson cover at general linear rank one

Let \(F\) be a nonarchimedean local field containing a primitive
\(n\)-th root of unity with \(n\geq1\). `kpRankOneArithmeticCocycle`
constructs the parameter-\(c\) cover of \(\mathrm{GL}_1(F)\). It uses the
symplectic kernel of the actual \(\mathrm{SL}_2(F)\) Steinberg projection
from `typeARankOneMatsumotoKernel`. The coefficient map evaluates the
symplectic symbols by the inverse arithmetic Hilbert symbol.
`kpRankOneArithmeticCocycle_apply` computes the resulting cocycle as
the determinant Hilbert pairing raised to \(c\).

Kazhdan and Patterson use the Hilbert symbol of Weil, Chapter XIII,
§5, Proposition 6, which applies the Artin map of the second argument
to an \(n\)-th root of the first. The arithmetic symbol
`KTheory.hilbertNormResidue` applies the Artin map of the first
argument to a root of the second, so by skew symmetry the source
symbol is its inverse. This cocycle is therefore the inverse of the
source cocycle, that is, the source cocycle composed with inversion
on \(\mu_n\). Inverting the coefficient coordinate is an isomorphism
of the two extension groups over \(\mathrm{GL}_1(F)\), which restricts
to inversion on \(\mu_n\). A representation is genuine for a faithful
character \(\epsilon\) of one cover exactly when it is genuine for
\(\epsilon^{-1}\) of the other. The splitting statements below are
unchanged by the inversion, since a symbol value is trivial exactly
when its inverse is.

An \(n\)-th power in the determinant variable pairs trivially with
all field units in either position. The section over such a matrix
therefore commutes with the whole cover. Intersect the open
power-determinant subgroup with the integral matrices to get the
homomorphic section `kpRankOneOpenSplit`. In the tame case the pairing
vanishes on pairs of integral units, giving `kpRankOneIntegralSplit`
on the full integral subgroup. Conjugation preserves this lift locally
because the power-determinant subgroup is open and its section is
central. The compatible cover topology comes from `LocalSplitData`.
Every rank-one matrix is diagonal, and its upper-unipotent subgroup is
trivial. Thus the tame lift has the diagonal, permutation and
upper-unipotent normalizations in `kpRankOneIntegralSplit_normalized`.
The diagonal restriction determines this lift on all integral
matrices. `existsUnique_kpRankOneIntegralSplit` expresses the resulting
existence and uniqueness under the source condition \(|n|_F=1\).

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), §0.1, pp. 38–44 (PDF pp. 5–11), for the inverse-symbol
  pushout, determinant twist and integral splitting.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- A. Weil, *Basic Number Theory*, 2nd ed., Springer (1973), Chapter
  XIII, §5, Proposition 6, printed p. 260, with Chapter IX, §5, printed
  p. 185, and Chapter XII, §2, printed p. 224, for the argument order
  of the Hilbert symbol used by Kazhdan and Patterson.
  [DOI 10.1007/978-3-662-05978-4](https://doi.org/10.1007/978-3-662-05978-4)
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
  semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5,
  Corollary 5.11, pp. 30–31 (PDF pp. 31–32), for the symplectic kernel of
  the Steinberg projection.
  [DOI 10.24033/asens.1174](https://doi.org/10.24033/asens.1174)
