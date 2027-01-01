# Reading extended factors with a change of central data

James Arthur, *A stable trace formula II. Global descent formulas*,
§1, (1.1), and §4, pp. 54–56, (4.6), uses stable unipotent coordinates
in two different central data on the endoscopic centralizer. This module
collects the two changes of presentation needed to use a comparison of
stable evaluations in that formula.

* `TestTransfer` keeps the transfer relation, existence on all tests,
  the possibly absent image of a stable index in the extended basis,
  and evaluation on matching tests. It can be obtained from the proper
  transfer hypotheses `HasTransfer` and `MatchesBasis`. For the principal
  datum one can use equal tests on both sides, with a stable label sent
  to itself. `entry` is the corresponding entry of the basis change,
  with zero for an absent image. The lemma `support` gives unipotent row
  support if every present image of the chosen label belongs to a
  unipotent part.
* The type allows two place sets so that an equality of stable Levi
  labels transports the entire target, including its place set and
  basis. `pull_entry` follows by eliminating that equality.
  `ProperRow.Model.entry_jordan` then identifies the resulting entry
  at the stable Jordan label with `ProperRow.factor` of the original
  auxiliary pair, by considering both possibilities for its image.
* `DerivedChange` relates tests and sends a derived stable index to the
  stable unipotent index used for transfer, preserving the evaluation on
  related tests. `same` uses equality. `ofMatching` and `inverse` use the
  two directions of `DerivedMatching.labels_iff` for aligned bases. Here
  related tests have the same germ on the derived group near its
  unipotent set.

These comparisons are internal consequences of the indicated transfer and
derived basis hypotheses. No compatibility of the two regular transfer
expansions is asserted here.
