# Principal tame levels are sufficiently small

This module proves that a principal congruence level of the away reference
lattice of a prime-local Harris datum is sufficiently small in the sense of
`TameLevelSufficientlySmall` (`Langlands/Shimura/PEL/HarrisKottwitzIntegralRepresentability.lean`)
as soon as its level is divisible by a prime \(q\ge 3\) different from \(p\).
This is the classical fact that the principal congruence subgroup of level
\(m\ge 3\) is neat, in the form used for the representability of
Kottwitz's moduli problem at a prime \(p\) of good reduction [Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), §5]: an element of finite order that is congruent to \(1\) modulo
\(q\) on a \(\mathbb Z_q\)-lattice is \(1\) (Serre's lemma). The argument at
the place above \(q\) is the one of `congruenceLevel_torsionFree`
(`Langlands/Shimura/Unitary/TorsionFreeLevels.lean`), with the local order
there replaced by the right order of the lattice spanned by an integer basis
of the reference lattice.

## The right order of a lattice spanned by a basis

Namespace `Langlands.Shimura.SmallLevels`. Let \(A\) be a \(\mathbb Q\)-algebra
with a finite basis \(b\), and \(v\) a finite place of \(\mathbb Q\) with
completion \(\mathbb Q_v\) and valuation ring \(\mathcal O_v\); write
\(1\otimes b\) for the base-changed basis of \(\mathbb Q_v\otimes_{\mathbb Q} A\).

- `latticeRightOrder b v`: the non-unital subring of
  \(\mathbb Q_v\otimes_{\mathbb Q} A\) of the elements \(z\) such that, for
  every \(i\), all coordinates of \((1\otimes b_i)\,z\) in the basis
  \(1\otimes b\) lie in \(\mathcal O_v\). These are the \(z\) that map the
  \(\mathcal O_v\)-span \(L\) of \(1\otimes b\) into itself by right
  multiplication, the right order of \(L\) (without its unit when
  \(1\notin L\)). Closure under multiplication is proved by expanding
  \((1\otimes b_i)zz'\) in the basis.
- `mem_latticeRightOrder`: the membership condition, by definition.
- `eq_zero_of_forall_mem_powMul_latticeRightOrder`: if \(q\) is a natural
  number lying in the prime ideal of \(v\) and \(x\) lies in
  \(q^k\cdot\Lambda'\) for every \(k\), where \(\Lambda'\) is
  `latticeRightOrder b v` (`powMul`), then \(x=0\). Each coordinate of
  \((1\otimes b_i)x\) is \(q^k\) times an element of \(\mathcal O_v\), so its
  valuation is at most \(|q|_v^k\) for every \(k\), and it is \(0\) because
  \(|q|_v<1\). Hence \((1\otimes b_i)x=0\) for all \(i\), and writing \(1\) in
  the basis \(1\otimes b\) gives \(x=0\).

## Smallness of principal levels

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`,
for a prime-local Harris datum `Dat` with a chosen integer reference lattice
(`ReferenceLattice`), its away reference lattice \(\Lambda\) in
\(\mathbb A_f^{p}\otimes_{\mathbb Q} A\) (`awayReferenceLattice`) and the basis
\(b\) of \(A\) extending a \(\mathbb Z\)-basis of the reference lattice.

- `repr_changeCoefficients_mem_of_mem_awayReferenceLattice`: for a finite
  place \(w\) of \(\mathbb Q\) not above \(p\) and \(y\in\Lambda\), the
  component of \(y\) at \(w\) has coordinates in \(\mathcal O_w\) in the basis
  \(1\otimes b\) of \(\mathbb Q_w\otimes_{\mathbb Q} A\). By
  `awayReferenceLattice_eq_span_basis`, \(\Lambda\) is spanned over the
  integral prime-to-\(p\) adeles by \(1\otimes b\), whose components at \(w\)
  are the basis vectors and whose scalars have \(w\)-components in
  \(\mathcal O_w\).
- `tameLevelSufficientlySmall_of_awayPrincipalCongruence`: let \(q\ge 3\) be a
  prime, \(w\) a finite place of \(\mathbb Q\) not above \(p\) whose prime
  ideal contains \(q\), and \(m\) a multiple of \(q\). Every tame level \(U\)
  whose subgroup is the principal congruence subgroup
  `Dat.awayPrincipalCongruence m` satisfies `TameLevelSufficientlySmall D p U`,
  witnessed at the place \(w\): every element of \(U\) whose component at
  \(w\) has finite order has trivial component at \(w\).

  Proof. Let \(g\in U\) and \(X\in(\mathbb Q_w\otimes A)^\times\) the algebra
  part of its component at \(w\). Since \(g\) lies in the principal congruence
  subgroup, \((1\otimes b_i)(g-1)\in m\Lambda\) for every \(i\), so by the previous
  lemma every \((1\otimes b_i)\,q^{-1}(X-1)\) has \(\mathcal O_w\)-integral
  coordinates; that is, \(X-1\in q\cdot\Lambda'\) for the right order
  \(\Lambda'\) = `latticeRightOrder b w`. If the component of \(g\) at \(w\)
  has finite order, so does \(X\), and `eq_one_of_isOfFinOrder`
  (`Langlands/Shimura/Unitary/TorsionFreeLevels.lean`), with
  `eq_zero_of_forall_mem_powMul_latticeRightOrder` for the separation
  \(\bigcap_k q^k\Lambda'=0\) and the absence of \(q\)-torsion in
  \(\mathbb Q_w\otimes A\), gives \(X=1\). The similitude factor \(c\) of the
  component then satisfies \(c = X^{*}X = 1\), so the component at \(w\) is
  trivial.
