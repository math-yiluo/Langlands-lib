# A simultaneous choice of twisted compact tests

`twistedFiltration` proves `TwistedFiltrationStatement` at the full
generality of its five universe parameters. The proof combines
`whittakerPush`, `compactStability` and `twistedIsolation`.

## One pair of compact types at each large level

The proof applies `whittakerPush` once to the chart, lattice and norm
hypotheses. At every level $n$ of the eventual hypothesis on the levels,
it feeds the conjugator $a$, the paired `WhittakerCoordinates`, the
conductor and axis conditions, the map $q$ and the fixed side data
$U',Q',\chi',K'$ with the character `inversePhase ψ β z (t n)` into that
result. This gives an ambient compact type $C$ on $K_n$ and a fixed type
$c$ on $K'$ together. The proof keeps the following properties of the pair.

* The ambient type has group $K_n$, is factored with respect to
  $(U,\chi,Q)$ and is invariant under $\theta$.
* `whittakerPush` gives the intertwiner bound only for elements
  $\mathrm{Ad}(a)e(v)$ with $v\in M$ and $qv=v$. The hypothesis on
  $U\cap K_{n+1}$ writes each of its elements in this form. So every element
  of $U\cap K_{n+1}$ that intertwines $C$ lies in $K_n$.
* The fixed type has the common phase of `CommonPhase` with constant
  $\nu(K')^{-1}$. The volume hypothesis $\nu(K')=dT(Z_n)$ replaces it by
  $dT(Z_n)^{-1}$. By definition `inversePhase ψ β z (t n)` is the pairing
  character at $-t_n^{-2}z$.
* The scalar $r$ is positive, and there are an ambient test $v$ with
  $r\int v\,d\mu=1$ and an element $a$ such that $P$ applied to $v$ and the
  test function of $c$ is the pullback of the test function of $C$ by the
  twisted translation by $a$.

## Extension to all levels

The auxiliary lemma `TwistedFiltration.choosePairs` turns this eventual
existence into one sequence of pairs. If the property holds from level $N$
on, the pair at level $n$ is the chosen pair at level $\max(N,n)$. Let $C_n$
and $c_n$ be the two components.

The group equality $C_n.K=K_n$ holds eventually, and so does its shift
$C_{n+1}.K=K_{n+1}$. Together with the monotonicity of $K_n\cap U$ and
$K_n\cap Q$ this gives `CompactType.Nested` from $C_n$ to $C_{n+1}$ for
large $n$. The auxiliary lemma `TwistedFiltration.nested` gives nesting
from $C_n$ to $C_m$ for all $m\geq n$, by induction on $m$ and
composition of the two inclusions.

## Stability and isolation

The hypotheses that elements of $U$ eventually lie in $K_n$ and that
$Q\cap K_n$ eventually lies in every open subgroup transfer to $C_n.K$
through the group equality. The factorization, the nesting and the
intertwiner bound on the next positive factor (again by the shifted
group equality) are the remaining hypotheses of `compactStability`. It
gives `CompactType.Approximates` and `CompactType.Stable` for $C$.

Eventual invariance under $\theta$ is a property of the chosen pairs.
Positivity of $r$ follows from any one valid level, since $r$ does not
depend on $n$. Finally, the phase of $c_n$ and the tensor identity for
$(C_n,c_n)$ are the two eventual hypotheses of `twistedIsolation`. With the
orbit data $\Gamma,r_0,z$, the square homogeneity, the support conditions
and the `OrbitPatch` hypothesis, that result gives `IsolatesCompact` for the
same family $C$. Its Fourier transform is `pairingFourierSB ψ hs hn dT` and
its lift is `tensorLift f P u`.
