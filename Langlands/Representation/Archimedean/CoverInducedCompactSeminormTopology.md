# Continuity of left seminorms on the induced compact picture

`inducedFamilyToCompactSmooth` sends the common carrier
`InducedFamilyCompactPicture` for a finite central cover to smooth compact
sections. To restrict an ambient derivative family, view each compact Lie word
as a word in the full Lie algebra and restrict the corresponding derivative to
the lifted maximal compact. The inclusion identifies the compact and ambient
one-parameter subgroups. The induced covariance relation with zero split
coordinate and identity unipotent element supplies the compact right Levi
covariance.

For compact lifted maximal compact and complex Banach coefficients,
`continuous_inducedFamilyCompactLeftWord` makes each left word continuous into
the supremum-norm space of continuous functions. The topology on the common
carrier is coinduced by the compact restriction at parameter zero. On the
ambient sections, the full word coordinates are continuous by construction
in the topology of uniform convergence on the compact subgroup. The topology
on their continuous representatives in the supremum norm is induced by this
uniform convergence topology.

At each step in a left word, the mixed derivative formula takes a continuous
linear combination of right basis derivatives using the compact adjoint
coordinates. The supremum-norm bound for this combination gives continuity,
and uniqueness of the derivatives identifies the mixed formula with the left
word. `continuous_inducedFamilyCompactLeftSeminorm` follows by summing the norms
of the finitely many basis words up to the specified order.
