# Counting compact conjugation fibres

For the integration argument of Wallach, *Real Reductive Groups I* (1988),
§§7.4.3–5, pp. 244–247, only an upper bound on the number of branches is
needed. This adaptation of `CompactCartanOrbitalFibres` uses regularity in
the ambient group.

Inclusion of the linear compact group into the zero group induces an injection
on the quotients by the corresponding realizations of the elliptic Cartan.
Together with the inverse Cartan identification it intertwines the conjugation
maps. A nonempty compact fibre restricted to regular Cartan elements thus
embeds into an ambient fibre over a regular conjugate. The known count for
the latter gives `ellipticFibre_bound`, including finiteness. The empty fibre
satisfies the same bound immediately.
