# Testing a specified packet with Weil weights and GL head traces

`LocalSystem.ProperWeilAssignedStatement` is a conditional reduction of the local
comparisons of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §§1.5, 1.6 and 1.10](https://arxiv.org/abs/2410.13504v3).
Fix a non-tempered parameter over a p-adic field, a presentation $q$ with
at least one GL block, and the packet and operators in the table.

For each inducing label take a [detecting level](ProperHeadCorner.md) for
the reference GL head. Assume agreement of the two traces on a basis of
their joint double-coset values, of size at most two per block. The point
selection can depend on both representations. The other inputs are the
tensor catalogue with inducing coordinates along the given Weil map,
determinant and twist compatibility, the ordered Weil comparisons,
the mixed Levi and reflection results, the pure range and smaller-degree
hypotheses, reflection data, proper charts, principal reduction, overlap
geometry for simple sides and the two induction trace formulas.

The conclusion is [AssignedCriterion](ProperAssigned.md). Inside any open
subgroup there is a compact open level in the identity component. At each
smaller compact open level one can select at most $(P+1)D$ cosets, where
$P$ counts the presentations and $D$ is the order of the full component
quotient. For these points and every finite enlargement, the section checks
and the vanishing assignment defect characterize `ProperModel` for the
specified packet. Together with the tests on any chosen family of simple-side
overlap bases they characterize `ProperPacket` for that packet and the
section of $q$. The bound counts cosets and excludes the overlap tests.
The statement asks for these equivalences without asserting that the checks hold.
