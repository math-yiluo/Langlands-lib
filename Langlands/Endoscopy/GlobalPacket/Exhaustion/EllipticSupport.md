# Elliptic support of the proper terms

`EllipticSupportStatement` applies the standard block comparison of
`HeckeBlocksStatement` and lower-degree support in `HeckeInductionStatement`
to the elliptic case of the discrete spectrum comparison in Arthur, *The
Endoscopic Classification of Representations*, §1.5, pp. 45–46, Theorem
1.5.2, and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2. The assertion
concerns spectral labels before applying any packet character identity.

Assume lower-degree support and exhaustion (`R.Below n`), separation of the
ambient unramified classes by the standard coordinates (`Φ.Separates`) and
uniqueness of the block sum fitting an unramified family (`Φ.Rigid`). Let
`ψ` be a linear parameter of degree `n` whose blocks are individually fixed
by the given duality and occur without repetition. Duality includes the
conjugation in the unitary setting.

* At the class `Φ.c ψ`, a proper endoscopic product satisfying
  `Φ.ProductBlocks` has radius `Φ.t ψ`. Its two summands are elliptic,
  disjoint and add up to the given parameter, with the relabelling of
  the blocks already incorporated.
* At the same class no `Φ.LeviSource` exists at any radius. Indeed a
  positive general linear part would occur together with its dual.
* Take any level and joint display, transfer map on classes and Hecke
  Levi system as in the statement. Assume `H.Inducing`, the standard block
  rule for selected inducing parts. In the fibre at this class and any
  radius, every selection for a proper regular class is empty. Thus the
  actual proper remainder is zero on all level tests.

The standard block rule, separation and uniqueness are inputs. The result
does not exclude proper endoscopic products at the parameter radius.
