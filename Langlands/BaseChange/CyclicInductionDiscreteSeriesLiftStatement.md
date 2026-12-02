# Cyclic automorphic induction of discrete series

`Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement` states
Theorem 8.1(A)(i) of Henniart–Herb in characteristic zero.

Let \(E/F\) be a cyclic extension of nonarchimedean local fields, with
generator `σ₀`, degree \(d\), and the finite-dimensional module topology
on \(E\). Let \(m>0\). The `Circle`-valued continuous character `κ` has
kernel the norm subgroup \(N_{E/F}(E^\times)\). The basis `b` of \(E/F\)
and the element `e₀` of \(E^\times\), with
\(\sigma_0(e_0)=(-1)^{m(d-1)}e_0\), specify the transfer factors. The
condition on `e₀` is the construction in §3.2 and §3.3 of Henniart–Herb.
Changing these choices has the effect described in their §3.7.

For every irreducible representation \(\tau\) of
\(\mathrm{GL}_m(E)\) square-integrable modulo the centre, the statement
gives an irreducible admissible unitarizable representation \(\pi\) of
\(\mathrm{GL}_{md}(F)\), a linear endomorphism \(A\) and a scalar \(c\).
`JacquetLanglands.IsSquareIntegrable` incorporates a unitary central
character and implies admissibility, which supplies the proof used in
the trace of \(\tau\).

The conclusion `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` gives the
intertwiner from the determinant twist to \(\pi\) and the nonzero
constant in the character identity for regular matching functions.
The output also includes genericity of \(\pi\) for a continuous nontrivial
unitary additive character of \(F\). `Whittaker.IsGeneric ψ r` uses
matrices of size \(r+1\), so the conclusion reindexes the action along
the size equality \(r+1=md\). The degree condition and \(m>0\) ensure
that this index exists, including rank one. The local extension can
be ramified and \(\tau\) can be Galois-stable.

## The simple trace formula argument in the source

In §8.2 Henniart and Herb realize the given local extension at one
place \(v_0\) of a global cyclic extension, and take two auxiliary
inert unramified places in §8.4. The pseudo-coefficient of \(\tau\) at
\(v_0\) has nonzero orbital integral on the regular elliptic set
(§8.3). The auxiliary matched pair from Theorem 7.9 supplies the
supercuspidal tests. Approximation at the three places gives a rational
regular elliptic class with nonzero orbital integrals at the prescribed
places. Support near that class and the remaining local choices in
§§8.5–8.7 isolate a nonzero geometric contribution. The resulting cusp
has component \(\tau\) at \(v_0\) and has a nonzero trace against the
chosen factor at every other place.

The comparison in Theorem 7.7 uses the simple formula on the upper group
and the character-weighted simple formula on the lower group. In
§§8.8–8.11 it is applied with spherical variations away from a finite
set and arbitrary regular matching pairs at \(v_0\). The Rankin–Selberg
pole test in Lemmas 8.11 and 8.13 identifies the upper cusps in the
selected Hecke fibre with the conjugates of the chosen cusp. The
comparison of their traces with the selected lower cusp gives the
local identity with a scalar independent of the test pair at \(v_0\).
Section 8.12 uses a regular elliptic test at which the sum of the
conjugate characters is nonzero to show that the scalar is nonzero.
The lower representation inherits unitarizability and genericity
from the cuspidal spectrum. The unramified hypotheses of Theorem 7.9
and of the spherical fundamental lemma apply at the auxiliary places
and the places of spherical variation, respectively.

The Lean proposition concerns the existence and character identity in
8.1(A)(i). The independence of `κ` and the equalities of local factors
are the other assertions of 8.1.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
`henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
Theorem 8.1(A)(i), printed p. 173, and proof §§8.2–8.13, printed
pp. 173–179. For the transfer data and character identity see
§§3.1–3.7, printed pp. 139–142, and §3.9, printed p. 143.
For the trace comparison and auxiliary pair see Theorems 7.7 and 7.9,
printed pp. 167–169 and 172.
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
