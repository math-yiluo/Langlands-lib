# Regular stable conjugacy and norm matching on a unitary chart

The theorem `unitaryChartConjugacy` proves both comparisons in `UnitaryChartConjugacy`. The lemmas `isUnitaryStablyConjugate_iff_datumConjugate` and `isUnitaryNormOf_iff_datumConjugate` express them in the ambient linear group of `chartUnitaryDatum`.

The forward directions apply `exists_chart_conjugator`, which descends geometric conjugacy by comparing separable characteristic polynomials in the completed matrix factors. For the reverse directions, conjugation by a chart element becomes geometric conjugation under the composite of `linearUnit` and `geometricUnit`. The compatibility `linearUnit_chartUnit` identifies the geometric image of the unitary point. In the norm comparison, the conjugated element is the twisted norm. The passage to the local datum uses the identification of the unitary image with its chart coordinates and the norm comparison `chartDatumLinearEquiv_norm`.

The comparisons implement the regular stable-class and norm identifications of item U7 of `notes/harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md` in the base-change setting of Kottwitz. [Robert E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Mathematica 60 (1986), pp. 238–239 and 243–244](https://www.numdam.org/item/CM_1986__60_2_237_0/).
