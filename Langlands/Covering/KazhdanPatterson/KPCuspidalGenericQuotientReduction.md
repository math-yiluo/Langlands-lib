# Applying local lifting to an irreducible witness

`Langlands.KazhdanPatterson.kpCuspidalGlobalCorrespondence_of_genericQuotient` proves `KPCuspidalGenericQuotientReductionStatement`.

The local argument is `irreducibleMetic_of_genericQuotient`. Fix a finite place. By `kpCuspidalGenericComponent`, choose a generic component $\pi$ over the absolute value completion with the required isotypic occurrence. This uses triviality on the split centre. Since $\pi$ is irreducible, `IsCuspidalRealizationLocalComponent.metic_iff_quotient_presentation` turns the given metic component condition into a surjection from a metic representation to $\pi$.

The field has characteristic zero by transport along the isomorphism of completions. For every $1<i\le r$, the first conjunct of `KPMezoAssumptionOne` gives $\gcd(n,i)=1$. Apply the assumed `KPGenericMeticQuotientStatement` to the surjection. The result is meticity of $\pi$ itself, so $\pi$ supplies a single witness to both meticity and irreducibility.

With this witness the assumed `KPIrreducibleMeticLocalComponentLiftStatement` gives local lifting in the range needed by `kpCuspidalGlobalCorrespondence_of_restricted_local`. Applying that theorem with the assumed `KPCuspidalLiftedTraceIdentityStatement` gives the original correspondence. These three inputs remain hypotheses of the implication.
