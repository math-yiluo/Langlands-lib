# The valuation ring at a prime of an integral closure

Let \(R\) be a Dedekind domain with fraction field \(K\), and let \(B\) be
its integral closure in a separable algebraic extension \(\Omega/K\).
The lemma `exists_mul_eq_of_valuation_le_one` describes the elements of the
valuation ring of a valuation \(v\) on \(\Omega\) for which \(B\) is integral
and \(Q=\{b\in B\mid v(b)<1\}\) is a prime. If the restriction of \(v\) to
\(R\) takes a nonzero element to a value strictly below one, every \(x\)
with \(v(x)\leq 1\) has \(xb=a\) for \(a,b\in B\) and \(b\notin Q\).

This is the localization at the center of the valuation, as used in
Serre, *Local Fields*, Chapter I, §7 and Chapter II, §3. The Lean proof
passes to \(K(x)\), whose integral closure of \(R\) is Dedekind. The
contraction of \(Q\) is nonzero because it contains the image of the
given element of \(R\). The localization there is a discrete valuation
ring with fraction field \(K(x)\). Its image lies in the restricted
valuation ring since every denominator has value one. A valuation
overring of a discrete valuation ring is equal to it whenever the
overring is proper, so the two rings agree. The localization
representatives in this finite extension give \(a,b\) in \(B\).
