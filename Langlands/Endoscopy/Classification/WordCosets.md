# Linked coset expansions in degree induction

`WordDegree.of_cosets` supplies the [degree induction](WordDegree.md) from one induction catalogue, mixed comparisons, and two kinds of parabolic coordinates. This is a conditional reduction for the p-adic local induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10.

## The two coordinate calculations

`MarkedCoordinates` uses the model already chosen for a self-dual presentation. It assumes second countability of the group, unimodularity of the group and Levi, and parabolic coordinates with the specified half character. These give normalization by `ParabolicModel.Coordinates.normalized`.

`CosetModel` chooses a parabolic and an `OriginChart` on an unmarked induction. The same countability and unimodularity hypotheses are used. Second countability of the general linear factors follows from the parabolic section and the factor embeddings. The test condition concerns the graph of descent on [cosets in the identity component](ArthurCosets.md) for a cofinal family of compact open subgroups.

`ArthurSpan` is the complex span of pairs of tests supported in their respective identity components and admitting linked pure matches at the two Arthur representatives. Only the sum needs to be on the graph. This permits different transfers for the summands and requires no character relation for a sum of matching tensors. `cosetSums_of_pure` handles the special case in which each graph pair has a single linked match. For an `UnmarkedPair` each supported generator belongs to `OriginPairs`, so the coset criterion gives `Spanned`. Together with normalization, this proves `CosetModel.spanning`.

## Application

The catalogue gives the general linear strings in the mixed range, where either the whole-group tests on the distinct-good locus or the word comparisons remain inputs. Once the local packet conclusions are available, `ParabolicAt.of_catalog` uses marked coordinates on length-one self-dual presentations in the non-tempered co-tempered range. In the absence of repeated self-dual blocks, off the tempered and distinct-good loci, it uses the ordinary induction trace statement and the coset model on the selected unmarked pair. The proof leaves the coordinates, transfer comparisons, mixed tests and ordinary trace theorem as hypotheses.
