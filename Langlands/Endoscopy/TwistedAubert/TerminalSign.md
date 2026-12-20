# Detecting the sign on an irreducible quotient

`TraceDiagram.Detects m q A β` asks for one vector with nonzero image under
the quotient map `q` on which the degree operator induces $(-1)^m\beta A$.
This isolates the normalization calculation needed for the twisted Aubert
identity of AGIKMS §4.1, pp. 80–81. The scalar $\beta$ is arbitrary here.

Suppose the resolution ends at degree $m$ in an irreducible admissible
quotient. Commutation with the differential preserves the incoming boundaries,
which are the kernel of `q`. Thus the operator has the same image under `q`
on any two lifts of the same vector (`op_quotient`). This includes degree
zero, where the boundary space is zero.

When both operators intertwine the actions with the same twist, the images of
lifts satisfying the comparison form a subrepresentation. The detecting vector
makes this subrepresentation nonzero. Irreducibility makes it the whole
quotient, and independence of lifts proves `op_signed`. Applying
`TraceDiagram.alternating_eq` and linearity in the operator cancels the two
factors $(-1)^m$. Thus `alternating_signed` gives $\beta$ times the twisted
distribution of $A$ for the same Haar measure.
