# One selected column per inducing occurrence

The distinguished action is the action by the ambient component character of the full flip on at least one summand over each inducing occurrence. `ComponentColumnActionsStatement` isolates the application of Corollary 6.5.2 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), pp. 118–119, to this part of the scalar relation. It uses component-tempered standard modules.

Fix a local system, a common field, a presentation, a count with a splitting, and multiplicity freedom of the ambient packet. The two implications are separate.

1. `ComponentColumnRows` gives `HasComponentStarTests` for this count. For each inducing occurrence the input chooses a block index, standard row, inducing data, summand and selection. The inducing data include the one-block condition. The chosen selection must have both `ComponentScalarEvidence` and a `ComponentColumn`, with the normalizers, paths, nonvanishing and action data specified there. The conclusion supplies the scalar germ and the specialized operator comparison on the selected row.
2. `HasComponentStarTests` for this count gives the distinguished action for **every** count and splitting of the same presentation. The test can use any split inclusion of the selected summand in the binary induction. Only one test per inducing occurrence is required, even if there are two highly non-tempered summands.

This is a conditional reduction. The construction of the two-column families and the general comparison of Artin orders with the component characters remain separate hypotheses in the first implication. The second implication also applies when the tests are obtained independently.
