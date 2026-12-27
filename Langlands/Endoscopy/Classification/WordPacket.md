# Local packet relations from supported word comparisons

`WordPacket` records the point and row normalizations of the local relations, constancy of the pairing on each label, the scalar action on every embedding, unitarity in the tempered range and one implication for unitarity in the mixed range. Here mixed means neither tempered nor co-tempered. The implication applies if some presentation has a positive number of self-dual linear factors. No such presentation needs to be chosen to obtain the character relations. This separation is useful for a parameter with pairs of non-self-dual blocks.

## Obtaining the operator laws

`WordTests` combines the supported ordered and intertwining comparisons with the principal comparison, the parabolic conditions and the even orthogonal regularity and vanishing conditions. At the unit it requires normalization of the unpaired operators. An empty presentation takes its residual extension directly from the pairing. A positive presentation requires a normalized parabolic and `ProductTests` on the Levi. In `WordTests.normalized`, only this last case uses the second endoscopic character relation and constancy on fibres at the residual key. The degree decreases strictly there. `WordPacket.residual` extracts both facts from the smaller packets, including when a label occurs more than once.

## At a single key

`PureRange.word` starts with the pure ranges, the smaller-degree component conclusions, the smaller `WordPacket` results and `WordAt` in the mixed range. The pure cases reuse `PureRange.selected`. The distinct good case can use `WholeTests` and isolation. In that case a positive presentation would contradict `DistinctGood.noProper`.

The other option in `WordAt` gives the linear strings and `WordTests` with row matching. The tensor catalogue in the strings proves dimension preservation under conjugate duality. The product calculation gives the action laws, and `supported_of_strings` supplies all the constituent lists. `SupportedTests.tests` and `DescentTests.relations` give the character relations, pairing constancy and scalar action. The pairing values are signs by the elementary component group calculation. The endpoint hypothesis from the pure ranges converts row relations into point relations. Given a positive presentation, `proper_ind_unitary` and `NormalizedTests.positive` also give target unitarity.

These are derived implications for Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10. The supported trace comparisons and normalization hypotheses are inputs. At a mixed parameter with no positive presentation the conclusion here gives no unitarity assertion beyond the stated implication.
