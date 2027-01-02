# The local unitary packet of a global discrete summand

In `Langlands.Global.UnitaryMatrixModel`, `IsLocalGlobalCompatible F E E' κ b cGL q L eL N`
is a condition on a local packet system, identifications of its groups and a
general linear correspondence. It isolates the localization at the chosen
finite place in C. P. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, arXiv:1206.0882v5, §3.3, p. 56. The
classification used there concerns the smaller unitary factor. The
definition tests only dimensions **strictly less than** \(N\).

## Fields and groups

Take a quadratic extension of p-adic fields \(E/F\) in a tower over
\(\mathbf Q_p\). Let \(E'\) be a finite subextension of the chosen closure
of \(F\), with a \(\mathbf Q_p\)-algebra isomorphism \(\kappa:E'\simeq E\).
The condition applies when this identification respects \(F\) and the
quadratic character \(q\) on \(W_F\) has kernel
\(W_{E'}=\texttt{weilSubgroup F E'}\). Use `intermediateWeilOf F E E' κ`
to identify \(W_E\) with this subgroup. The map `cGL` is over \(E\).

Fix the parity `b` and write \(d=\texttt{SplitBC.size b m}\), so
\(d=2m\) or \(2m+1\). `PacketPointIdentifications F E b q L` gives the
type of the family `eL`. For each \(m\) and parameter class \(\psi\) of
`unitaryIndex q d`, it identifies the topological group at that key
in the packet table of `L` with `QuasiSplitUnitary.points F E b m`.

## Which representations are compared

For each \(d<N\), start with an irreducible representation \(\pi\) of the
unitary matrix group square integrable modulo its centre for a Borel Haar
measure on the quotient. Use **any** of the following data as in
`UnitaryGenericGlobalizationStatement`, writing \(H/K\) for the global
quadratic extension to distinguish it from the packet system `L`.

* A totally real field \(K\), a totally imaginary quadratic extension
  \(H\), a basis and nontrivial automorphism, a place \(u\) with unique
  place \(z\) above it and a compatible `IsFieldAt` identification with
  \(E/F\). The levels are standard hyperspecial at every other finite
  place and integral in the chosen basis almost everywhere.
* An automorphic discrete summand \(P\) for the signed group and a nonzero
  equivariant map \(T_u\) from \(\pi\) to \(P\) with the specified fixed
  vectors, as in `IsDiscreteGlobalization` for the given quotient data.
* Cuspidal summands \(P_j\) over \(H\) satisfying `IsGenericGlobalParameter`
  for \(P\) away from \(u\). Their positive degrees \(N_j\) sum to \(d\).
* Irreducible admissible representations \(\tau_j\) of
  \(\mathrm{GL}_{N_j}(E)\) with nonzero linear maps \(T_j\) into \(P_j\),
  equivariant for the action through \(E\simeq H_z\) and `placeInclusion`
  at \(z\). The spaces of \(\pi\) and the \(\tau_j\) share universe `y`.

## Required packet occurrence and standard parameter

There must be a parameter class \(\psi\) and a degree \(d\) representation
\(\phi_0\) on \(W_{E'}\times\mathrm{SL}_2(\mathbf C)\) satisfying the
following two conditions.

1. `QuasiSplitUnitary.IsTemperedOccurrence` holds. Transport by `eL m ψ`
   identifies \(\pi\) with the model of a packet occurrence. A tempered
   representative of \(\psi\), with Arthur coordinate set to one, agrees
   with \(\phi_0\) on the subgroup through the ground map. This uses the
   untwisted standard embedding.
2. There are parameters \(\rho_j\) on this same Weil subgroup giving the
   \(\tau_j\) under `IsGLParameterOf` through `cGL` and `intermediateWeilOf`.
   Positivity is available from the generic global parameter. There exist
   a bijection \(e:\coprod_j\mathrm{Fin}(N_j)\simeq\mathrm{Fin}(d)\)
   and a single \(A\in\mathrm{GL}_d(\mathbf C)\) such that
   \[
   A\phi_0(t)A^{-1}=\operatorname{reindex}_e
      \bigl(\operatorname{diag}_j\rho_j(t)\bigr)
   \]
   for every \(t\in W_{E'}\times\mathrm{SL}_2(\mathbf C)\).

For \(d=0\) the packet convention is that of the trivial group and the
sum is empty. The predicate imposes a compatibility condition even in
this case. It makes no assertion that arbitrary packet tables, choices
of `eL` or maps `cGL` satisfy the condition.

## Origin of the condition

Mok's Theorem 2.5.2, p. 35, describes the discrete spectrum, and (2.5.1),
p. 34, assembles the global packet from the local ones. For the standard
choice of packet data, the image of the classifying global parameter
agrees with the given GL sum at almost every place by the spherical tests.
Uniqueness of isobaric support for general linear groups by strong
multiplicity one identifies the two supports. In particular the support
has no nontrivial Arthur factor, since such a factor would give real norm
shifts of a unitary cuspidal representation. Its localization at \(z\)
therefore gives the sum of the local parameters of the \(\tau_j\).
The nonzero local maps pick out the local factors by irreducibility and
the restricted tensor product decomposition. The global packet supplies
the local occurrence. Square integrability modulo the centre forces this
member to be tempered, excluding a generic localization with nonzero
Langlands exponents. This is the compatibility used after Lemmas 3.3.2
and 3.3.3 on p. 56. The definition records this consequence at \(u\)
without a classification assertion in degree \(N\).
