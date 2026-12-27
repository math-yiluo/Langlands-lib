# Local Levi grading from the global layers

In vol. 1, I.5.9 (1)–(2), p. 139, Mœglin–Waldspurger compare the
filtration on simultaneous tests with the one on their localizations.
This module constructs `Diagram.JetFiltration` from the global `Layers`
of `SimultaneousTransfer.Filtration`, restrictions on jet spaces and
conditions on the individual stable cuspidal germs.

`pairDegree` numbers ambient elliptic data by zero and shifts the degrees
of the proper Levis up by one. `extend_degree` proves the global extension
property for an entire degree of invariant cuspidal terms. At degree zero
it puts zeros on all proper pairs. This uses the inclusion of the chosen
ambient cusp spaces in the kernels of the relevant and irrelevant
restrictions. At positive degree it applies `ProperLifting` at each Levi
representative and then `SourceGrading.lift` simultaneously. The comparison
of the extended map with transfer of constant terms gives the desired
values at the chosen degree and zeros above it.

`CuspGerms` specifies lower restrictions on each stable space and the
subspaces `null` representing zero germs on their targets. It requires
that the stable cusp space is their joint kernel and is preserved by pair
automorphisms. Its `localized` hypothesis is the individual cuspidal germ
identity of I.5.5 (2), p. 130 in abstract form. A test has lower restrictions
in `null` exactly when it is the sum of a cuspidal test and a test with
zero localization. The `tower` hypothesis links each of those lower
restrictions, at each occurrence, to vanishing at an irrelevant restriction
or at an occurrence of strictly larger degree.

For a solution of the localized equations in the given filtration step,
`leading` uses the irrelevant equations and the vanishing above the step
to put every lower restriction in `null`. The cuspidal germ identity now
supplies a cuspidal representative of the leading term. `filtration`
combines this argument with `extend_degree`. The finite average preserves
cuspidality by the action hypothesis and preserves the kernel of localization
by `JetRestrictions.average_zero`. The individual germ identity and the
incidence of the lower restrictions are inputs to this construction.
