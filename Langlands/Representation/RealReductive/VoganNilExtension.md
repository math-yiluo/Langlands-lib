# Extending a Levi module by an action of the nilradical

For a theta-stable parabolic `Q`, `IsNilAction` specifies a linear action
of its nilradical on a Levi module. It must be covariant under the compact
Levi group and Levi Lie algebra and respect the nilradical bracket.
`extendByNil` makes the same space a module of the parabolic pair with
unchanged compact action. This is the semidirect product construction used
when extending a coinduced module from the Levi to the parabolic.

Subtracting the section of the Levi projection gives the nilradical component.
The extended action adds the Levi action of the projection to the specified
action of that component. On a pair of Levi elements the bracket identity is
the Levi representation law. For mixed brackets it follows from infinitesimal
covariance and skew symmetry, and on the nilradical it follows from the
specified commutator identity. Compact covariance follows on the two summands
separately. A tangent vector is real and belongs to the parabolic, so
`mem_levi_of_real` puts it in the Levi and its nilradical component vanishes.
The differential condition thus reduces to the differential condition on
the original module along the geometric projection.
