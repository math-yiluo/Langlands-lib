# Cuspidal correspondence from lifting irreducible metic components

`Langlands.KazhdanPatterson.KPCuspidalGenericQuotientReductionStatement` is an internal implication with conclusion `KPCuspidalGlobalCorrespondenceStatement`, including Mezo's Assumption 1 and the original metic component hypothesis.

The three premises are as follows.

- `KPGenericMeticQuotientStatement` passes meticity to generic quotients over nonarchimedean local fields of characteristic zero when $n$ is prime to every integer from $2$ through the rank.
- `KPIrreducibleMeticLocalComponentLiftStatement` provides local lifts for components with an irreducible metic witness.
- `KPCuspidalLiftedTraceIdentityStatement` gives the lifted trace identity and the span condition on the discrete spectrum.

The distinction between the first two premises is essential to this formulation. The global hypothesis allows a witness that is a reducible normalized induction. Passing to a generic quotient may change the inducing blocks. The first premise addresses that change under the numerical condition supplied by Assumption 1. This implication does not require the unrestricted `KPMeticLocalComponentLiftStatement` and does not establish any of its three premises.
