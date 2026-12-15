# Choosing finitely many standard presentations

The descent in Vogan, *Representations of Real Reductive Lie Groups* (1981),
Proposition 6.6.7(c), printed pp. 415–416, uses finiteness at a fixed
infinitesimal character. The following steps implement the choices needed
to apply the parameter comparison of Lemma 6.6.6, printed pp. 414–415, in
the positive chamber convention.

* `finite_representatives` starts with any family of simple modules with a
  common character for a group of inner type. By `infinitesimalCharacterFiniteness`
  each is isomorphic to some entry of a finite list. Choose such an index
  for each member. For each index in the image choose one preimage. Any
  two members with that index are isomorphic by composition through the
  list entry. In particular the resulting finite family still satisfies
  every condition used to select the original family.
* `standard_presentation` uses `langlandsQuotientExhaustive` for a simple
  admissible module. Compact conjugation puts its parabolic in standard
  position relative to a prescribed minimal pair. The transported data are
  Langlands data and give the same simple quotient by
  `langlandsQuotientConjugation`. The trace dual of the real part of the
  parameter then supplies the vector used to measure its squared norm.
* `canonical_quotient` compares the Harish-Chandra action witnessing the
  Langlands quotient with the canonical action. The identity on the induced
  representation induces an equivalence of these modules by
  `isEquivalent_harishChandraModule`. Composing with the given surjection
  gives the required quotient of `hilbertGKModule`.

These choices allow one to compare parameters after selecting a single
presentation per representative. No invariance of the chosen vector under
a change of presentation is needed.
