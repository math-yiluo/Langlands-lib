# Recovering an external Hilbert sum from characters

`SumEquivalenceStatement` is an internal reduction for the discrete Hilbert sums
of Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, pp. 34–35,
Theorem 2.5.2 and (2.5.1)–(2.5.8).

Assume `TraceMatchStatement` and `TraceEquivalenceStatement`. A joint complex
star algebra, possibly without identity, acts on a Hilbert space `H` and
separately on spaces `K i`. Each action has zero common kernel. Each algebra
element acts by trace-class operators on `H` and each `K i`, with a uniform
operator bound across the `K i` for this element. The unordered sum of the
coordinate traces must converge to the trace on `H` for every element.

Then there is a surjective complex linear isometry from `H` to the Hilbert sum
`lp K 2` intertwining every action coordinate by coordinate. There is no prior
trace-class assumption on the summed operator. The index type may distinguish
several copies of the same representation and may be empty. Specifying the
indices, proving their character sum and identifying the relevant algebra
remain separate mathematical requirements. The conclusion concerns only this
algebra, including when it consists of symmetric tests.
