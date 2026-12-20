# Weak comparison for a globalized standard image

`GlobalizedWeakStatement` gives the scalar comparison of AGIKMS Appendix D.2 under explicit hypotheses on a globalization, on the restricted sum of Arthur or Mok, and on the individual place models. It joins the standard-image and packet calculations to the separation and localization in `LocalizedWeakStatement`.

## Standard data and sum

Fix a `TablePlace` $P$ including its packet table, Haar measures, word $z$, intertwiner and matching data. Require presentation of the row, a lift in the identity subgroup, and `LocalDetection` for that word. Use `StandardRow` on the Weil source of this row. The ordinary and unitary cases take the respective simple data of `WeakGlobalization.LocalData`. Fix the simple globalizations, `Places` and `Infinity` for a setting with the specified seed, image rules and coordinates for the family with finite centralizer center. The compactness hypothesis is on the additive adelic quotient in the setting.

Use the global and distinguished local sign presentations $A,Q$ and the residual presentation $M$. Require `Pattern` in the selected regime, the determinant condition when imposed on raw signs and, in the regular case, reflection on every doubled class. The index set of the simultaneous family $D$ is `Signs.X A cse`. It runs over the projected simultaneous reflections in the regular case and the full group for the exceptional double and triple. `Signs.Coordinates` identifies the components and their images at the distinguished place. The distinguished place is specified by this localization and the local models below. No identification of places is deduced from the abstract type of $D$.

Use `D.Inputs` for local transfers, archimedean comparison and the matched spherical units. Require a proof of `D.comparison.Summed` given the assembled parameter, its finite tests and the family tests of `Spectrum`. This is the identity

$$
  \sum_i\bigl(D.\mathrm{endoscopic}(i,z_i,T)-D.\mathrm{operator}(i,f,T)\bigr)=0
$$

for each simultaneous test with source $f$, targets $z_i$ and extra finite set $T$. For the exceptional ranges this requires the corresponding full sum. A sum over only elliptic terms does not justify the extension. The statement does not derive this hypothesis from stabilization or construct the transfer data.

## Models at the selected component

Take the real Levi packet system `Infinity.Packets` and a bijection from the archimedean indices to the infinite places. Use `RealInduction` at each of these places with maps from its allowed bi-$K$-finite tests. Require the following realizations whenever both lifts read the prescribed packet class in the coordinates matching the standard blocks.

* `SourceAt` transports the representation and operator to the residual occurrences, with pushforward Haar measure the restricted Haar measure, and evaluates source tests by the outer average. `OnOccurrences` includes the inverse ambient index on the paired operator. Retained auxiliary places need such a source and local detection for their own table data.
* At the distinguished place `TargetAt` uses the same source map and requires preservation of matching on extended tests and the ordered product of the two connected values. Each factor uses its own connected normalization.
* For each identification of the summation range with the residual group obtained by subtracting the selected component and inverting the indicated injective Levi map, require `RealInduction.Localizes` at every real index. This specifies the translated components and the splitting of the actual matrix traces by induction occurrences.

## Conclusion

There is a tagging of the packet classes by the standard blocks and a raw vector $a_0$ of class sums of the component of $z$. Some global index maps to $Q(a_0)$. For this index `TablePlace.WeakWith` holds. A single $e\in\mathbb C^\times$ gives the stable value as $e$ times the operator trace on every matching local pair, and the endoscopic table value as $e$ times the word value on every supported table test and matching pair, with the shift by $s_\psi$. The scalar is left undetermined.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
