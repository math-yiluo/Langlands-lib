# The exceptional comparison on a realized row

`CriticalExceptionalStatement` specializes the exceptional family argument to the component forms used in `CriticalGlobalStatement`. The critical cases occur in Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–332, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §7.4, pp. 201–204. The rank-one correction comes from Arthur, Proposition 4.5.1, pp. 208–211, (4.5.11)–(4.5.15), and Mok, Proposition 5.7.4, pp. 135–137, (5.7.14)–(5.7.22).

Fix an assembled row of critical degree, outside the regular regime and the singleton symplectic double. Take a realization at a simple datum $e$, a selection, and a place index $j$. Assume the indicated trace, balance, rank-one, expansion, positivity and product results. Given resolutions with spectral bounds, a finite cover containing $e$, admissibility, symmetric transfer and lifting at $e$, the statement supplies surjectivity at $e$ and a model of the discrete traces. For the unitary series it requires the outer group to be trivial.

The remaining implication uses this same model. For each reading of determinants and compatible component identification, suppose local forms are given. On every corresponding set of separated component forms satisfying the identities and products, require the following data.

* A common model for `Balanced`, `ClassicalComparison` and `Away` outside $e$, and a rank-one block of the barred group.
* A proper Levi packet expanding the two terms, induced actions with decompositions of their negative spaces, finite activity and finite range on Hecke bounds.
* Localization of the positive expansion including the correction, for every indicated choice of positivity witness and negative-space models. Its correction coefficient is
  $$
    \frac{\iota(e)}{4}\,
    \frac{[\operatorname{Out}(e):\operatorname{Out}(e)_\psi]}{|\mathcal S_\psi|}.
  $$

These hypotheses imply `GlobalData.Produces` at $j$. This supplies the exceptional Arthur pair on the specified terms, or the Mok pair for every required labeling in the symplectic double and orthogonal triple cases. The implication leaves the existence of the realization and the local and spectral inputs open.
