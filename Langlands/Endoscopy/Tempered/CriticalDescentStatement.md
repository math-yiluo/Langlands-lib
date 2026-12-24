# Choice and descent of the ordinary comparison fibres at a critical lift

`CriticalDescentStatement` uses the ordinary parameter attached to the homomorphism `ξ` of `CriticalRow.Realization`. Its input `Selection` supplies determinant coordinates and, in the regular case, rotations on the doubled blocks. The finite-place component forms `X` may use any barred realization of this parameter. The same member of the simple family, its symmetries and the distinguished place enter both products.

* In the regular case the identity component of the barred group admits a torus chart. In the other cases a `RankOneCover` of the original centralizer is required and yields a `RankOneBlock` in the barred realization.
* One can choose Weyl fibres over all parameter components with at most one regular class per fibre. Elliptic representatives come from the given `SigmaStatement`. The choice precedes the specification of the operator and endoscopic values.
* For each fibre with a regular class one needs a linear form giving the value there and factoring on products as `opHere` times `opAway`. On each nonempty elliptic fibre `FibreDescent.Endoscopic` supplies a based product, conjugation invariance and the transfer and induction data through a common Levi. These hypotheses imply `FibreComparison.Descends` on the full symmetric test space, including the shift by the distinguished component on the endoscopic side.

The conclusion supplies the descent input to the ordinary level comparison. The individual trace identities, the exceptional cover and the based transfer data remain separate inputs. The equality of the operator and endoscopic forms is never assumed.

## Mathematical origin

This specialization of `FibreDescentStatement` and `RankOneCoverStatement` uses the critical component calculations and the two product factorizations in the following sources.

* J. Arthur, *The Endoscopic Classification of Representations*, §4.2, p. 174, (4.2.4)–(4.2.5), and §4.5, pp. 202–203 and 207–209, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, Lemma 5.3.1, pp. 110–111, and §5.7, pp. 134–135, (5.7.12)–(5.7.15), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
