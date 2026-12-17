# Diffuseness of trace integrals for twisted covering blocks

For operators $A_i(x),B_i(x)$ on a family of Hilbert spaces and an operator
$Y_{i,x}(a)$ for each letter, `kpIntertwinedWordSeries` assigns to a word
$\ell$ the sum

$$
 \sum_i \int \operatorname{tr}\left(B_i(x)
   \left(\prod_{a\,\text{in}\,\ell}Y_{i,x}(a)\right) A_i(x)\right)\,d\mu_i(x)
$$

with products in list order. This definition uses the total integral and
infinite sum operations. The estimates enter in the theorem below.

`KPDiffuseWordExpansion.of_cover_twists` treats a countable family of real
locally compact normed parameter spaces with additive Haar measures. The
letters are integrated standard tests and their adjoints at finite places
outside a given finite set. Assume all those places are tame, with chosen
uniformizers and topological field identifications of completions. Assume
`KPMezoAssumptionOne` and continuous unitary local actions. At each such
place and almost every parameter the action is generated as in
`KPCoverBlockTwist` and the input operator $A_i(x)$ has range fixed by the
lifted integral group. Finally assume $B_i(x) A_i(x)$ is almost everywhere
trace class with integrable trace and summable integrals of the absolute
traces.

The resulting word function has a diffuse expansion at any chosen place
outside the set. The modular character computation gives inversion
invariance of each local Haar measure. Countability gives simultaneous
almost-everywhere fixedness and scalar action, using `Generates.scalar`
for the latter. Each family of parameters satisfies `IsKPIntervalTwist` by
`CoverBlockTwist.interval`. The integrated corner criterion of
`KPContinuousHeckeAction` gives the expansion, with null fibres at the
chosen place on the support of the density. This argument presupposes the
local models and empty-word trace estimates.
