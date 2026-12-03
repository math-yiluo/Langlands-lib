# Conjugation of canonical unipotent lifts

`eq_of_pow_eq_of_isGLUnipotent` proves uniqueness of \(e\)-th roots
among unipotent matrices when \(e\) is invertible in the field.
In characteristic zero the proof passes through the uniqueness
of locally unipotent endomorphism roots. In characteristic \(p\),
every unipotent matrix in rank \(r>0\) has order dividing \(p^r\),
so an inverse to \(e\) modulo \(p^r\) recovers the matrix from its
\(e\)-th power. In rank zero the matrix group is a subsingleton.

For a central extension with kernel killed by \(e\), consider the
intersection of the upper unitriangular group with its preimage
under conjugation by a fixed matrix. The canonical \(e\)-th roots
stay in this intersection by uniqueness after conjugation. The
intersection is nilpotent, so `subgroupPowerSplitting` provides a
unique section there. `conj_glUpperUnipotentSplitting` compares the
restriction of the upper unitriangular section to its conjugate by
this uniqueness.

The standard radical section is the restriction of the upper
unitriangular section by the same uniqueness. Hence if conjugation of a
canonically lifted radical element projects into a second standard
radical, the conjugate belongs to its canonical lift. This is
`conj_mem_kpStandardUnipotent`. The cover compatibility in
Kaplan–Szpruch §2, printed p. 4365 (PDF p. 4), motivates this
intersection formulation, which is proved using power roots.
The retained source is identified in
[Cuspidal geometric lemma inside a covered standard Levi](KPLeviCuspidalGeometricLemmaProof.md).
