# Testing contraction in an ambient split chart

The differential of a closed subgroup inclusion is injective and commutes
with the base change comparison. Restricting an ambient representation with
injective differential therefore gives one on the smaller group. The
`Restricts.expand` identity says that it computes the same matrix after zero
coordinates are inserted at missing roots. The smaller pinned character lattice
is identified with the original lattice by the chart, so the same rank bound
allows `NilpotentContraction.of_nilpotent_differential` to be applied there.
