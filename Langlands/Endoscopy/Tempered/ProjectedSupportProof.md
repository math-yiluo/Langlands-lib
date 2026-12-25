# Returning from the weak comparison to supported tests

`Langlands.Endoscopy.Tempered.projectedSupport` proves
[`ProjectedSupportStatement`](ProjectedSupportStatement.md) at all of its
universe levels. It composes two theorems:
[`projectedWeakWithCompanions`](ProjectedWeakWithCompanionsProof.md), which
produces one scalar \(\varepsilon\) occurring both in a proportionality on
projected tests and in a comparison on the original supported tests, and
[`projectedRemoval`](ProjectedRemovalProof.md), which shows that this scalar is
one. Write \(d\) for the source index `Prow.sourceIndex`.

1. The proof destructures the hypothesis `ProjectedData Prow` into the
   arguments of its constructor. A fixed class \(b\) of the selected family
   `L.select pick` is sent to the fixed class \(\langle \mathrm{pick}\,b, \_\rangle\)
   of `L`. Since `CharacterFamily.select` takes the representation of `L` at
   \(\mathrm{pick}\,b\) and `FixedClass` is the subtype of indices whose
   representation is isomorphic to its Weyl translate, the invariance proof of
   \(b\) is reused unchanged. Composing the given intertwining maps `R` and
   Levi identifications `A` with this map gives the paired operators of the
   selected family, which are those named in the `SourceSelection` hypothesis.

2. The source index is nonzero: `TablePlace.sourceIndex` is the
   `ECR.Kind.index` of the group kind of the source parameter, and a case split
   on the kind followed by `norm_num` checks each value.

3. Apply `projectedWeakWithCompanions` to the row, its presentation, the lift in
   the identity component, the involutive averaging automorphism, the global
   and sign data, the parabolic `P` with lift `w`, the selected family with the
   restricted operators, copy number \(n_1=d\), the source selection, the two
   classical packets with their charts and the test relation, and \(u_0=1\)
   together with the hypothesis on `ProjectedAt` at the distinguished place.
   The globalization hypothesis of `ProjectedData` is the disjunction of the
   ordinary alternative (`Signs.ArthurCase` or `Signs.MokCase`) and the
   companion alternative (`Signs.ArthurCompanion` or `Signs.MokCompanion`); it
   is passed as it stands, so both alternatives are covered. The theorem gives
   \(\varepsilon\ne 0\) such that
   * `Proportional (Prow.projectedMatch V₁.c V₂.c matchTest) op st` holds with
     scalar \(1\cdot\bigl(\varepsilon\cdot \mathrm{scale}(d,d)\bigr)\), where
     `op` is the sum of traces of the paired operators on the fixed inductions
     and `st` the unit-weight distribution of the product of the two packets;
   * for every supported packet test \(f\) at \(s_0\), the word component plus
     the Arthur element, and every matching endoscopic test \(h\), the
     endoscopic value of \(h\) is \(\varepsilon\) times
     `Prow.R.value Prow.p Prow.z f`.

4. Apply `projectedRemoval` with \(n_1=d\), \(u_0=1\) and this \(\varepsilon\),
   using the remaining data of `ProjectedData`: the classical Levi comparison,
   the Jacquet, splitting and genericity hypotheses, the regular test, the three
   outer compatibilities and the `SmoothStrong` hypotheses with
   \(d_r(b,1)=1\). Its two comparison hypotheses are the two conclusions of
   step 3; the first one matches because its scalar
   \(u_0\bigl(\varepsilon\cdot\mathrm{scale}(d,n_1)\bigr)\) is the scalar of
   step 3 when \(u_0=1\) and \(n_1=d\). The last conclusion of
   `projectedRemoval` requires \(u_0=1\) and \(n_1=d\), both true by
   reflexivity, and gives \(\varepsilon=1\) together with
   `InducedLabels.Supported Prow.R Prow.p Prow.z`. The proof returns the
   second component, which is the identity on the original supported tests at
   the original word.
