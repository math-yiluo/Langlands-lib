# Rank-one averages of compact unitary representations

Let a compact group act continuously, unitarily and irreducibly on a
finite-dimensional complex Hilbert space \(V\). For a right-invariant
probability measure, `unitaryRankOneAverage` integrates the conjugates
by the inverse action of the rank-one operator
\(v \mapsto \langle w,v\rangle z\). The Hermitian product is linear in its
second argument.

The theorem `integral_inner_smul_inv_eq` computes the resulting operator
as \(\langle w,z\rangle/\dim V\) times the identity. Right invariance makes
the average commute with the action. Its eigenspace for any eigenvalue
is closed, nonzero and invariant, so irreducibility forces the average
to be scalar. The trace of the rank-one operator gives the scalar.

Bernstein–Krötz use Schur orthogonality for the ambient compact group
in §12.1.1. Their spherical contraction in §12.1.4 obtains its leading
scalar from the integral of the seed over the opposite unipotent group.
The rank-one average here supplies the compact calculation for a
vector-valued extension with an irreducible unitary inducing representation.
[*Smooth Fréchet globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684)
