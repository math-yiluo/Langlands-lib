# Trivial-datum lifts through the central projection

This is the fixed-centre calculation for the induction in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.7, pp. 157–158.
The parameter and index conventions come from §3.1, p. 136. The Lie
algebra recursion on p. 139 uses the trivial Levi datum here.

Work in one torus \(T\), with fixed subgroup \(F\) and dual root
evaluations \(e_i\) indexed by a finite set \(I\). Write
\(Z_R=F\cap\bigcap_{i\in R}\ker e_i\). Fix Levi roots \(M\). For
\(M\subseteq R\subseteq I\), use `LiftCoset` with parameter \(1\),
Levi centre \(Z_M\), and ambient centre \(Z_R\). Thus a lift is a
class of \(z\in Z_M\) modulo \(Z_R\), viewed inside \(T/Z_R\).
The surviving set \(S=\{i\in R:e_i(z)=1\}\) contains \(M\).
The induced fixed centre in this model is \(Z_S\). In particular the
torus and fixed action are held constant through the recursion.

`lifts` uses `EndoscopicLifts` with identical comparison and endoscopic
Levi centres. Its Levi index is one. Ellipticity is the condition that
\([Z_S:Z_R]\) is finite, expressed as a nonzero relative index.
The denominator in `tower` is precisely this index. The trivial class
retains \(R\). If all of \(R\) survives, the chosen representative
lies in \(Z_R\), so the class is trivial. Hence every proper step
strictly decreases the number of surviving roots. All subsets containing
\(M\) are permitted as nodes, without a root system assertion about
arbitrary subsets.

`ParameterTowerStatement` asserts finiteness of the elliptic set at
every node, independence of the representative, and the identity-class
formula. Given a homomorphism to another system mapping \(F\) onto its
fixed subgroup and preserving the individual evaluations, it also asserts
that applying this homomorphism to representatives gives a bijection on
the full lift spaces, preserving the base class, surviving roots and
indices. The resulting `StableTower.Matches` relates equal nodes with
multiplier one. In particular this comparison retains distinct lifts
with identical surviving roots. The homomorphism conditions for
restriction to the initial coroot lattice are those of `FixedDualStatement`.
