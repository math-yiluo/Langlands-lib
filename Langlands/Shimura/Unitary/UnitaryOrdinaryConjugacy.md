# Gram parameters for ordinary unitary conjugacy

Let \(\sigma\) be an algebra involution of a \(k\)-algebra \(A\) (`AlgebraInvolution k A`)
with unitary group \(U=\{u\in A^\times : u\,\sigma(u)=1\}\) (`σ.unitary`). This module
describes, inside one conjugacy class of \(A^\times\), when two unitary conjugates of a
unitary element are conjugate under \(U\). It ends with Landherr's theorem in the form
needed for the Harris division datum.

## Gram values

`leftGram σ x` is the unit \(x\,\sigma(x)\). The module proves:

- `units_leftGram`: \(\sigma(x\sigma(x))=x\sigma(x)\).
- `leftGram_mul`: \((xy)\sigma(xy)=x\,(y\sigma(y))\,\sigma(x)\).
- `leftGram_eq_one_iff`: \(x\sigma(x)=1\) exactly when \(x\in U\).
- `leftGram_eq_leftGram_iff`: \(y\sigma(y)=x\sigma(x)\) exactly when \(x^{-1}y\in U\).

## Unitary conjugates

Let \(a\in U\).

- `conj_mem_unitary_iff_leftGram_commute`: \(x^{-1}ax\in U\) exactly when
  \(x\sigma(x)\) commutes with \(a\). The proof applies the automorphism
  \(g\mapsto\sigma(g)^{-1}\) of \(A^\times\) (`σ.inverseUnits`), which fixes \(a\), and
  rearranges the fixed-point equation for \(x^{-1}ax\).
- `unitaryConjugate_iff_leftGram_congr`: for any \(x,y\in A^\times\) the conjugates
  \(x^{-1}ax\) and \(y^{-1}ay\) are conjugate by an element of \(U\)
  (`IsTwistedConjugate σ.unitary (MonoidHom.id Aˣ)`) exactly when there is a unit \(c\)
  commuting with \(a\) with \(y\sigma(y)=c\,x\sigma(x)\,\sigma(c)\). In one direction
  \(c=y(xu)^{-1}\) for the conjugating unitary \(u\). In the other,
  \(u=(cx)^{-1}y\) is unitary by `leftGram_eq_leftGram_iff`.
- `unitaryConjugate_iff_leftGram_mul_norm`: suppose moreover that any two units
  commuting with \(a\) commute with each other (the centralizer of \(a\) in \(A^\times\) is
  commutative, as for a regular element) and that \(x^{-1}ax\in U\). Then the
  congruence becomes \(y\sigma(y)=x\sigma(x)\cdot c\sigma(c)\) for a unit \(c\)
  commuting with \(a\). The proof uses the previous criterion and the fact that
  \(x\sigma(x)\) commutes with \(a\).

So, within a regular ambient class, the unitary classes of unitary conjugates
correspond to the Gram values \(x\sigma(x)\) modulo the norms \(c\sigma(c)\) from the
centralizer. The statements hold over any commutative ring \(k\); applied over the
rationals and over each completion they describe the conjugacy classes that the
stabilized elliptic term of Clozel (1991), §4.2, formulas (4.4) and (4.5), printed
p. 122, groups together. There, for a regular elliptic \(\gamma\) with centralizer
\(T\), the rational classes stably conjugate to \(\gamma\) contribute
\(v(T)\,|\ker^1(F,T)|\) times the stable orbital integral (4.5), where \(v(T)\) is the
Tamagawa volume of \(T(F)\backslash T(\mathbb A)\) fixed by the normalization of (4.2),
printed p. 121. The stable orbital integral is a sum over the classes in
\(U(\mathbb A)\) that are stably conjugate to \(\gamma\) at every place. The Gram
congruence is an explicit description of the unitary classes inside one ambient
class.

## Local–global realization

`CentralSimpleUnitaryData.exists_leftGram_eq_of_local` concerns the Harris datum
\(D\): a central simple algebra \(A\) over a CM field \(F\) with an involution of the
second kind over the totally real field \(E\). Let \(b\in A^\times\) satisfy
\(\sigma(b)=b\), and suppose that for every place \(v\) of \(E\) there is
\(x_v\in(E_v\otimes_E A)^\times\) with \(x_v\,\sigma_v(x_v)=1\otimes b\) for the base
changed involution \(\sigma_v\). Then \(b=x\sigma(x)\) for some \(x\in A^\times\). The
proof applies the Library's `numberFieldLandherr` (Landherr's theorem) to the
involution of \(D\), viewed as a `FirstKindInvolution` over \(E\). Its action on the
centre is the nontrivial automorphism of \(F/E\) (`D.onCenter` with
`SU3Root.conjugation_unique`).

The rational ambient conjugacy of regular division units with the same reduced
characteristic polynomial is the Library's
`Langlands.TraceFormula.exists_divisionUnit_conj_of_reducedCharpoly_eq`. This module
does not restate it.
