# Finiteness of the roots of unity of a nonarchimedean local field

The module `Langlands.KTheory.LocalRootsOfUnityProof` proves the theorem
`Langlands.KTheory.localRootsOfUnity : LocalRootsOfUnityStatement.{u}`, the
statement `Langlands.KTheory.LocalRootsOfUnityStatement` of the module
`Langlands.KTheory.LocalRootsOfUnityStatement`. For every nonarchimedean
local field \(F\), of either characteristic, and
\(n = \#\,\mathrm{torsion}(F^\times)\) (computed with `Nat.card`), it gives
\(0 < n\), a primitive \(n\)-th root of unity in \(F\), and
`rootsOfUnity n F = CommGroup.torsion Fˣ`. On the way it proves
`Langlands.KTheory.finite_localTorsionUnits`: the torsion subgroup
`CommGroup.torsion Fˣ` is finite.

## The proof

**The norm.** Inside the proof \(F\) carries the norm
`Langlands.LocalGalois.localNormedField F` of the module
`Langlands.Galois.Local.AbsoluteDefinitions`. It induces the given topology
of \(F\), is ultrametric (`localNormedField_ultrametric`), and compares
elements as the valuation does (`localNormedField_le`). These instances are
local to the proof; the statement uses only the structures of
`IsNonarchimedeanLocalField`.

**Torsion units have norm one.** If \(x^m = 1\) with \(m > 0\), then
\(\lVert x\rVert^m = 1\), so \(\lVert x\rVert = 1\).

**A lower bound for primes.** Let \(p\) be the characteristic of the residue
field. For a prime \(\ell \ne p\), the image of \(\ell\) in the residue field is
nonzero, so \(\ell\) is not in the maximal ideal of the valuation ring and
\(\lVert \ell \rVert = 1\). Hence there is \(r > 0\) with
\(r \le \lVert \ell \rVert\) for every prime \(\ell\) whose image in \(F\) is
nonzero: take \(r = \lVert p \rVert\) if \(p \ne 0\) in \(F\), and \(r = 1\)
otherwise.

**No nontrivial torsion unit lies in the ball of radius \(r\) about one.** For
\(\lVert x\rVert = 1\), the ultrametric inequality and the identities
\(x^{j+1} - 1 = x(x^j - 1) + (x - 1)\) and
\(\sum_{i \le j} x^i - (j+1) = (x^j - 1) + \bigl(\sum_{i<j} x^i - j\bigr)\)
bound both \(\lVert x^j - 1\rVert\) and
\(\lVert \sum_{i<j} x^i - j\rVert\) by \(\lVert x - 1\rVert\), for every
\(j\). Let \(x \ne 1\) with \(x^\ell = 1\) for a prime \(\ell\).

- If \(\ell \ne 0\) in \(F\): from \((\sum_{i<\ell} x^i)(x-1) = x^\ell - 1 = 0\)
  the geometric sum vanishes, so
  \(r \le \lVert \ell \rVert = \lVert \sum_{i<\ell} x^i - \ell\rVert
  \le \lVert x - 1\rVert\).
- If \(\ell = 0\) in \(F\), then \(F\) has characteristic \(\ell\) and
  \((x - 1)^\ell = x^\ell - 1 = 0\), so \(x = 1\), a contradiction.

So a unit \(x\) of prime order has \(\lVert x - 1\rVert \ge r\). A nontrivial
torsion unit \(x\) has a power \(x^k\) of prime order, and
\(\lVert x^k - 1\rVert \le \lVert x - 1\rVert\); therefore
\(\lVert x - 1\rVert \ge r\) for every torsion unit \(x \ne 1\).

**Finiteness.** For torsion units \(x, y\),
\(\lVert x - y\rVert = \lVert x/y - 1\rVert\) because \(\lVert y\rVert = 1\),
and \(x/y\) is a torsion unit; so distinct torsion units are at distance at
least \(r\). The closed unit ball, the set where the valuation is at most one,
is compact by Mathlib's `IsNonarchimedeanLocalField.isCompact_closedBall`. It
is therefore covered by finitely many open balls of radius \(r/2\), and each
contains at most one torsion unit. Sending a torsion unit to the centre of a
ball containing it is injective, which proves `finite_localTorsionUnits`.

**The three conjuncts.** Let \(n\) be the order of the finite group
`CommGroup.torsion Fˣ`; it is positive because the group is nonempty. Every
element of a finite group of order \(n\) has \(n\)-th power one, and every
unit with \(n\)-th power one has finite order, so
`rootsOfUnity n F = CommGroup.torsion Fˣ`. Hence `rootsOfUnity n F` has
exactly \(n\) elements, and Mathlib's
`card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot`, which rests on the
cyclicity of finite subgroups of the units of a domain, gives a primitive
\(n\)-th root of unity.

## Source

C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
Publications Mathématiques de l'IHÉS 35 (1968), Chapter II, §3, printed
p. 169 (PDF p. 13), the paragraph before Definition (3.1): for a locally
compact non-discrete field \(k \ne \mathbb{C}\), the group \(E_k\) of roots of
unity in \(k\) is finite and hence cyclic of some order \(n_k\). The norm
residue symbol takes values in \(E_k\). For nonarchimedean \(k\), Theorem (3.1)
on printed p. 170 identifies the group of continuous Steinberg cocycles with
coefficients in \(A\) with \(\operatorname{Hom}(E_k, A)\) by composition with
the norm residue symbol. Moore states the finiteness of \(E_k\) without proof;
the argument above is a direct one. Literature
ID `moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
