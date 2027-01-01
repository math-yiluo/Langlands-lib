# Identifying the two lifts of a local building point

`tameLiftedEmbedding` proves `TameLiftedEmbeddingStatement`. This is the
building comparison needed in passing to maximal unramified fields in the
group descent argument of Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §12.9.1 through Proposition 12.9.4, pp. 463–465. The use of
apartment lifts corresponds to §9.8.2, pp. 375–376. The proof derives the
compatibility from the properties of the given embeddings and the Library's
rigidity and unramified fixed point results.

Use $a,b$ for the chosen unramified lifts over $F,l$ and $j$ for the given
local tame descent embedding. Their upper buildings are for $G_K$ and
$(G_l)_L$. Identify the latter group with $(G_K)_L$ through $G_L$.

1. `full_unique` applies `LiftComparison.upper_compare` to $b\circ j$.
   Validity provides common apartments. The apartment clause for $j$ gives
   the affine maps on translated apartments. An equivariant map affine on
   charts and fixed by the full coefficient action on the upper building
   must equal $b\circ j$, as proved in `LiftedCompatibility`.
2. `restricted_action` obtains a full action $U$ from `LiftedFieldAction`
   and restricts it along $\operatorname{Aut}_K(L)\to\operatorname{Aut}_F(L)$.
   The integer order is preserved, and `act_over` gives precisely the chart
   formula after conjugating by the tower isomorphism.
3. For an injection $I$ as in the statement, `lower_result` rewrites its
   equivariance using `towerBaseChangeIso_map_extend`. By `lower_fixed`, the
   composite $I\circ a$ is fixed by $U$. It is equivariant by `lower_smul`
   and affine on charts by `mapsCharts_lift` and composition. Uniqueness
   therefore gives $I(a(y))=b(j(y))$ for every local building point $y$.

The conclusion is conditional on the specified injection. This identification
does not construct it or compare depths. The parameter $e$ enters via the
local embedding hypothesis. Only the affine chart consequence of its
apartment clause is needed here.

The final Lean application uses `atIso` to check separately the predicates
in the tower isomorphism and the isomorphisms themselves. Their two
presentations differ by local abbreviations and proofs of instance properties.
The tactic constructs reflexivity proofs for both comparisons. Keeping the
isomorphism a variable during the first comparison prevents reduction of the
concrete pullbacks. The kernel checks the whole application against the
stated proposition.
