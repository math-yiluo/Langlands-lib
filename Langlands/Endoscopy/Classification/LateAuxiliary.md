# Finite auxiliary primes and their generic constituents

`LateAuxiliaryStatement` combines the arithmetic and local choices in
`LatePlaces`, `LateMarks`, `LateTame` and `LateFamilies`. It gives data
for the finite auxiliary part of Arthur, *The Endoscopic Classification
of Representations*, Proposition 7.2.1(iii)(a), pp. 397–399, and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, Proposition 8.3.1(ii)(b), pp. 237–238.

Take a totally real number field \(K\), an extension \(E/K\) of degree
at most two, a distinguished finite prime \(u\) of \(K\), a finite set
to avoid, positive generic ranks \(m_j\) on a finite index set \(I\),
and a first index. There is a single `Late.Places` with bound
\(B=\sum_j m_j\). Its primes avoid \(u\) and the given set, have a unique
prime above in \(E\) with unramified full local degree, and designate each
index as second index at least \(2^{|I|}\) times. The residue cardinality
at each base prime exceeds \(B\). Indeed all positive integers through
\(B+2\) are units there, whereas the residue cardinality vanishes in the
residue field.

`Late.Wv`, `degreeAt` and `wildAt` use the actual completion at a base
prime and its separable closure. At every selected prime, `UnitaryAt`
gives a quadratic character with even-degree kernel. Any prescription of
square-one signs on the parents then admits a family of tame lines on
that kernel with those signs and distinct labels across the whole family.
The local input is a cocycle of order the residue cardinality plus one.
This assertion is independent of the choice of \(E\). Identifying the
kernel with the upper Weil group when \(E/K\) is quadratic is separate.

For ordinary groups prescribe square-one characters at infinity and at
\(u\) for each parent. Parents outside the orthogonal set must have even
rank and both prescriptions trivial. The conclusion gives global Hecke
characters of square one realizing both prescriptions, trivial on those
alternating parents and nontrivial for orthogonal rank two. At each
selected prime `OrdinaryAt` gives, for every projection satisfying
`Late.Projection`, tame families with the prescribed parent ranks and
signs, distinct labels within each parent, and isolated slots for the
first and designated second parents. Their determinant products equal
the pullbacks of the corresponding global characters at this prime.
The rank-one variation allowing a tame ramified second mark is explained
in `LateMarks`. Outside the selected primes and \(u\), all the characters
are tame, all are trivial at dyadic primes and at most one ramifies at
any prime.

The statement leaves the existence of those reciprocity projections,
the global cuspidal lifts, and the realization of the lists in auxiliary
packet tables separate. In particular the outside conditions here are
on the proposed determinants.
