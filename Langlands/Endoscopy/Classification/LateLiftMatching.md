# Matching ordinary product tests from separate lifts

Arthur, *The Endoscopic Classification of Representations*, Corollary 4.1.3 and the remark on p. 170, relates orbits of lifts to the global components, retaining the choice of representative of the ambient parameter. The application here is the expansion at (7.4.7), p. 418, with Lemma 7.3.2, pp. 405–406, for the principal term. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, pp. 238–239, passes from (8.4.1) to the expansion in (8.4.2)–(8.4.3). `LateLiftMatchingStatement` gives a sufficient condition to construct the common product of transfer values in these restricted comparisons.

## Data for one ordinary test

Fix an assembly, `HeckeSetup`, sign data, local transfer systems at the distinguished and auxiliary places and an expansion of the ordinary stabilization. At a component $z$, `LiftValue` gives the product of one distinguished value, the common scalar $c$ and the auxiliary values. Each is a `TransferValue`, with the support and representative conventions of `LateTransferValues`. Different occurrences of $z$ may have different local tests realizing the transfers.

`LiftComparisons` requires a level realizing the ordinary test, a `StableLifts` family at that level with the original datum active, and a matching ordinary transfer at each datum. Write $O$ for the outside factor and $s$ for the global Arthur element.

* The principal datum has a local product $v_0$ at zero. `PrincipalClass` uses the very stage, composite map, class expansion at the parameter's radius and ordinary test of that datum. Its standard value is $O(s)v_0$. Outside unitary kind the input is `SimpleOrigin` with the full scalar and sign, or `Late.Siegel.Origin` with the standard value. In unitary kind it is `Late.Siegel.UnitaryOrigin`, which requires supplementary inputs only in even degree.
* For each other datum, specify a product $v_r$ at the component $z_r$ of each lift $r$. Use `ProperValue` with the orders of the lifts, their split signs and the values $O(s+z_r)v_r$. This includes the lower class data and induction on both factors. The ordinary transfer at an inactive datum may be nonzero.

## Conclusion

Assume both point character relations at each variable place. For each such comparison there is a unique function $T$ giving `TransferProduct` with scalar $c$ and `StableTest` with component values $O(s+z)T(z)$. The first assertion allows arbitrary $c$.

The second assertion takes an admissible outside space and a linear functional on it for each component. Suppose the lift comparisons exist with some positive $c$ on every expansion, every tuple of identity squares and each element of the outside product span. Use the specified `outsideTest` and evaluate the functionals on that same element. Then `ProductMatching` holds. This leaves the construction of the global systems, the orbit indexing, the individual comparisons and the point character relations as hypotheses. No nonvanishing assertion about the outside functional is made.
