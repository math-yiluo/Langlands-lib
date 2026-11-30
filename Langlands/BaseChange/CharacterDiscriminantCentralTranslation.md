# Central translation of the discriminant-weighted character

`weylDiscriminant_center_mul` uses the description of the center of `GL_n(F)` by scalar
matrices. Conjugation by `zg` on matrices agrees with conjugation by `g` when `z` is
central, so the characteristic-polynomial coefficient defining the discriminant is
unchanged. This holds over any field and in every rank.

`CharacterDiscriminantCentralTranslationStatement` gives the corresponding local
character identity over a nonarchimedean local field. If the admissible representation
acts on `z` by the scalar `a` and has local character value `b` at `g`, then `a * b`
is the local value at `zg`. Its discriminant-weighted norm is `‖a‖` times the weighted
norm at `g`. The proof combines `hasCharacterValue_mul_left_of_scalar` with the
discriminant identity. It applies wherever a local value is given.

For `n ≤ 1` the whole group is central. A square-integrable representation has a
unitary central character, so all weighted norms agree with the one at the identity
by uniqueness of local values. If the identity has no local value, any purported
value elsewhere could be translated back to the identity. This proves
`squareIntegrableCharacterDiscriminantBound_of_rank_le_one` without a character
existence premise.

Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), §3, Proposition 4, printed pp. 107–108, uses the scaling of the
normalized Jacquet character by a central character on the Levi to pass from a
compact estimate to a chamber estimate. The translation identity isolates the
central scaling calculation. The rank-zero and rank-one bounds follow directly from it.
