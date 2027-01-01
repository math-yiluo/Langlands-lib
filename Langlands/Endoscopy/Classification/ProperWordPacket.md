# From the prescribed proper packet to all word relations

`LocalSystem.word_iff_proper` relates two formulations of the local
character identities and intertwining relations of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §§1.6 and 1.10](https://arxiv.org/abs/2410.13504v3).
This is a derived equivalence. It concerns the packet in the table and
uses its fixed operators and transfer data.

Let the parameter be neither tempered nor co-tempered, and fix a
presentation $q$ with at least one GL block. Assume trivial endpoints,
`EmptyCharts`, the action laws for every positive presentation and,
in the even orthogonal case, signed pairs for $q$. Then `WordPacket` is
equivalent to `ProperPacket` for the row operators, the section of $q$
and the given packet. In particular the latter suffices for scalar action
on every embedding of every marked summand.

## Presentations with no GL blocks

`EmptyCharts` assumes identity-parabolic geometry, normalization of the
unit and the residual pairing formula on the inducing representation for
every presentation of length zero. This includes reindexings of equal
blocks. The pairing formula is imposed on each occurrence, using the same
extension for all copies of a given class.

The [residual extension laws](WordLaws.md) give the action laws for such
a presentation. By [evaluation at the identity](WordDistribution.md) each
word trace equals the packet distribution at its Arthur-shifted component.
Hence kernel words agree with the unit on subgroup indicators, since their
components have equal images in the full quotient. `EmptyCharts.descent`
uses kernel descent to obtain the action of the quotient. Applied to the
canonical whole-group presentation this gives a `WholeModel`, forcing
constancy of the pairing on each label fiber.

## Two directions

`ProperModel.scalar` uses the splittings for identity parabolics at length
zero and the supplied models at positive length. In both cases the trace
comparison and constancy on fibers allow `Models.acts` to give scalar
action. This step does not require multiplicity one. `word_of_proper`
combines the scalar relation with the second character identity to recover
the distributional intertwining relation. Trivial endpoints convert row
relations to point relations. The given unitarity proves both unitarity
clauses. This direction works without the mixed or signed-pair hypotheses.

Conversely, `WordPacket.mixed` gives unitarity using $q$.
`ALIR.properModel` uses the splittings in the distributional relation and
the action laws to obtain component actions. The word traces identify each
marking with the table packet. `ALIR.properPacket` now uses the reference
section to compute its distribution on all tests. For an even orthogonal
group, the determinant of the lifted word component equals that of the
representative since the central relation and Arthur shift have determinant
zero. The signed pairs for $q$ force vanishing on the complementary
component. The two character identities are taken from the row relations.
