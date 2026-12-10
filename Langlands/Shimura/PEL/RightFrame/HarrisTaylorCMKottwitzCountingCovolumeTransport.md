# Counting covolume under rational centralizer transport

`TransportedCountingCovolumeStatement` concerns a rational centralizer
transport between two rational similitudes of a central simple unitary
datum. It compares the quotient of the reference centralizer's adelic
slice by its rational image with the quotient of the lifted adelic
centralizer by its rational centralizer. Both left quotients are Borel.
The ambient measure on the lift is the pushforward of the reference
measure, and both quotient measures are compatible with counting on
their rational subgroups. The two quotients have equal total mass.

The proof `transportedCountingCovolume` identifies the rational subgroups
under the composite of the adelic slice equivalence and the centralizer
slice product equivalence. Their effects on the respective rational
subgroups give the quotient homeomorphism. The inverse of that
homeomorphism transports the lifted measure to a measure compatible
with the reference ambient measure and counting, by
`isCompatible_map_count`. The reference rational subgroup is closed and
discrete. Uniqueness of the compatible quotient measure identifies it
with the transported measure, whose total mass equals the mass on the
lift.
