# Endoscopic weighted integrals

This module combines the two different sums in Mœglin–Waldspurger, vol. 1,
II.1.12, pp. 229–230, and II.1.15, pp. 257–258.

For a relevant elliptic Levi datum \(\mathbf M'\), `AmbientTransfers`
uses the central parameters of `Stable` based at the element of
\(\mathbf M'\). Its auxiliary target for \(\mathbf M'\) is a Levi target
in each ambient space. `individual` evaluates `endoscopicWeighted` on
the stable inputs with weight

\[
 \frac{[Z(\widehat M')^\Gamma :
              Z(\widehat M')^\Gamma\cap Z(\widehat M)]}
      {[Z(\widehat G')^\Gamma :
              Z(\widehat G')^\Gamma\cap Z(\widehat G)]}.
\]

The nonelliptic terms are omitted. Stable rows on the auxiliary spaces
are supplied in their transfer measures. In the ordinary comparison these
are the rows with the induced system of II.1.11, including the stable row
of II.1.10 for the identity term in the inner case. For the variant they
are supplied as a function of the system. Transport of the weights and
identification with those stable integrals are inputs to the formula.

`LeviTransfers` uses a finite family with the geometric image property of
I.5.7 from distribution transfer. The proof of coverage and the choice
of relevant representatives are external endoscopy inputs. The condition
on the family is equality of its transfer image with `sourceGeom M`.
The formulas only use this image and the vanishing on relations, so they
also allow redundant representatives satisfying these conditions.

In the coordinates of this family, `transfer` is the sum of ordinary dual
transfers from stable geometric distributions. `weighted` sums the individual
integrals on the same tuple. `Descends` is the vanishing of the latter on the
kernel of the former. This is the conclusion needed from the vanishing
argument in II.1.15, used here as an explicit hypothesis. `integral` uses
`endoscopicIntegral` to choose a linear representative of the resulting row.
The geometric restriction is independent of the decomposition when `Descends`
holds.

`ComparisonInputs` pairs these rows with the invariant recursion for the
specified triplet and Levi. `ComparisonInputsB` uses the invariant rows
of `StableInputs` and the same Levi transfers for every system. The
records organize given mathematical inputs. They do not assert that
arbitrarily chosen recursion maps satisfy the comparison.
