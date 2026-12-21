# Positive rescaling of a paired extension

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 p. 30, defines the paired extension by a
character identity for matching tests. The comparison in §D.2
pp. 181–182 also involves indices of identity components. The following
algebraic implication isolates a way to check their relative normalization
using one occurrence with a fixed functional.

Let \(F_\xi,D_\xi\) be source and target distributions defining matching
and let \(T\) be the target character distribution. Assume that the
sum of twisted characters with operators \(A_a\) agrees with \(T\) on
every matching pair. Take positive integers \(s,t\) and a positive real
source multiplier \(u\), and set \(c=ut/s\).

`PositivePairingStatement` gives extensions \(B_a\) with underlying maps
\(c^{-1}A_a\), distributions \(F'_\xi=c^{-1}F_\xi\), and a multiplier
\(v=c^{-1}u\) with \(vt=s\). The rescaled character identity uses
\(F'_\xi,D_\xi\) for matching and the same \(T\). Every evaluation
\(F_\xi(f)=uz\) gives \(F'_\xi(f)=vz\).

`FinitePairedAction` exhibits \(A_a=\lambda(w)R(w)\), where \(R\) is
a representation, \(\lambda\) a character with values in complex units
and \(w\) an element of finite order. The representation and character
can come from different groups by pullback to their product. The
hypothesis is additional to being an intertwining equivalence.

Suppose that such data exist for one \(a\). If an injection \(i\)
intertwines \(C\) with \(B_a\) and some nonzero linear functional
satisfies \(\omega C=\omega\), then \(ut=s\), all the \(B_b\) agree
with the original \(A_b\) on underlying linear maps, and \(F'=F\).
In the intended application \(i\) selects a connected generic occurrence
and \(\omega\) is a Whittaker functional. Their existence and the
finite-order realization are separate representation-theoretic inputs.
