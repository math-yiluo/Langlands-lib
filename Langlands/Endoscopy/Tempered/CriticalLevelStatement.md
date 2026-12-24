# The ordinary level comparison on the assembled critical parameter

`CriticalLevelStatement` specializes the ordinary Hecke comparison to the seed of a critical row at its given standard degree. The radius and class are those of `E.linear assembled deg`. The map on classes is transfer through the selected simple datum. Its embedded parameter is obtained from the given global homomorphism by acting trivially on the Arthur factor.

The hypotheses include the fibre and level results and their listed prerequisites, the resolution of the simple family, ordinary stabilization and the invariant expansion at the specified radius, and the ordinary spectral and level conditions. They give the level and class expansions on the ordinary group and the specialization through transfer. The invariant expansion at this radius agrees with the given one.

For the further comparison use the same global homomorphism, component forms at the distinguished place, and distributions `TwistedBalance.distributions`. Assume the component identities and the datum coefficient equality. Each symmetric test must come from an admissible level with matching endoscopic tests and the radius hypotheses. The active identity datum must have coefficient one and stable value equal to the specified simple stable form. The two remaining level inputs are as follows.

* `LevelComparison.RegularAt` uses the proper traces on the actual transferred joint fibre. This hypothesis requires that the regular contribution in the comparison is accounted for by the proper terms.
* `LevelComparison.EllipticAt` uses the active endoscopic contributions after replacing the identity value by its prediction. Its translation uses the image of the distinguished element and the component $s_\psi$.

Both use the component signs, the index of the outer stabilizer as lift count and factor one. The result is `FibreComparison.Grouped` with coefficient equal to that index divided by the component order. The two constancy assertions `Descends` then give `EllipticFamilies.ClassicalComparison` on the same forms. Individual term identifications, descent and the coefficient hypothesis are independent inputs.

## Mathematical origin

This is the application of `CriticalFibreStatement` and the ordinary part of `LevelComparisonStatement` to one critical row. The properness restriction and the two expansions are motivated by the following passages.

* J. Arthur, *The Endoscopic Classification of Representations*, §§4.3–4.4 pp. 185–198 and §5.2 pp. 263–265, especially (5.2.5)–(5.2.6), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §§5.5–5.6 pp. 117–129 and §6.2 pp. 160–162, especially (6.2.3), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
