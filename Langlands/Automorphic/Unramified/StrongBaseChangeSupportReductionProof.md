# B5 and B6 from strong cyclic base change on support

The four theorems in `Langlands.Automorphic.Unramified` prove the B5 and B6 implications
and their totally complex forms, at all the universe parameters of their statements.
Each implication assumes `CyclicStrongBaseChangeSupportStatement`, the support form
of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Theorem III.5.1.
[Reduction statements](StrongBaseChangeSupportReductionStatement.md)

| Theorem | Target proposition | Certified reduction applied |
| --- | --- | --- |
| `cyclicWeakBaseChangeSupercuspidalReduction` | `CyclicWeakBaseChangeSupercuspidalReductionStatement` | `cyclicWeakBaseChangeSupercuspidalCertifiedReduction` |
| `cyclicWeakBaseChangeSupercuspidalReductionTC` | `CyclicWeakBaseChangeSupercuspidalReductionTCStatement` | `cyclicWeakBaseChangeSupercuspidalCertifiedReductionTC` |
| `towerBaseChangeHeckeComponentReduction` | `TowerBaseChangeHeckeComponentReductionStatement` | `towerBaseChangeHeckeComponentCertifiedReduction` |
| `towerBaseChangeHeckeComponentReductionTC` | `TowerBaseChangeHeckeComponentReductionTCStatement` | `towerBaseChangeHeckeComponentCertifiedReductionTC` |

Each proof applies the corresponding certified reduction to
`Langlands.BaseChange.certifiedLocalCyclicBaseChange`. This theorem provides local cyclic
base change of prime degree on supercuspidal classes, certified by σ-lifts for every
nonidentity element of the local Galois group. Supplying this argument leaves strong cyclic
base change on support as the sole premise of each implication.
[Certified local cyclic base change](../../BaseChange/CertifiedLocalCyclicBaseChange.md)

For both B5 reductions, the local theorem is applied at `.{uF, max uF uE}`. The local
step uses fields in `uF`, and `max uF uE` accommodates the local representation spaces
on both sides. For both B6 reductions it is applied at `.{uK, uK}`, the common universe
for the tower levels, their completions and their local representation spaces.
[B5 certified reductions](CyclicWeakBaseChangeSupercuspidalCertifiedReduction.md),
[B6 certified reductions](TowerBaseChangeHeckeComponentCertifiedReduction.md)
