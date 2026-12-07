# Lefschetz formula for a Frobenius-twisted correspondence

`FrobeniusCorrespondenceLefschetzStatement` states the trace formula for a
smooth proper \(X_0\) over a finite field \(k\) of cardinality \(q\). Write
\(X=X_0\times_k\Omega\) for the geometric fibre over an algebraic closure
\(\Omega\). The morphism \(F^j\) on \(X\) is the base change of the
\(q^j\)-power Frobenius of \(X_0\). The statement accepts any pullback square
exhibiting the geometric fibre.

The model correspondence \(C_0\rightrightarrows X_0\) has a finite étale
first leg \(c_1\) and a proper second leg \(c_2\). On the geometric fibre
the first leg \(c_1'\) is presented as the projection of a finite geometric
torsor. The second leg \(c_2'\) is the base change of \(c_2\). This
presentation uses the finite étale trace realized by `EtaleTorsorTrace.stageTrace`.

The coefficient ring is a complete discrete valuation ring \(\mathcal O\)
of characteristic zero with finite residue field of characteristic
\(\ell\ne\operatorname{char}(k)\), and \(K\) is its fraction field.
`IsLisseReductionSystem` presents a lisse integral system \(L\) by sheaves
of \(\mathcal O\)-modules indexed by \(n\ge 0\). Level \(n\) is étale-locally
constant with finite free value over \(\mathcal O/\mathfrak m^{n+1}\), where
\(\mathfrak m\) is the maximal ideal. The transition on each geometric stalk
from level \(n+1\) to \(n\) is surjective with kernel the
\(\mathfrak m^{n+1}\)-multiple of the source. Finite flat modules over the
local quotient rings are finite free. The coefficient morphism on \(C_0\)
is a map of systems \(c_2^*L\to c_1^*L\).

`frobeniusCoefficient` uses the commuting square over \(X_0\) and the
absolute Frobenius inverse image isomorphism to obtain the Frobenius
structure on the system \(S\) pulled back to \(X\).
`correspondenceCoefficient` transports the model coefficient morphism to
\(v'\colon c_2'^*S\to c_1'^*S\). In `globalOperator`, Frobenius pullback
with its coefficient map is followed by pullback along \(c_2'\) with
\(v'\), then by trace along \(c_1'\). `globalOperator_app` identifies each
component with these cohomological pullbacks and `stageTrace`.
The diagram in degree \(i\) uses `EtaleDerivedSections.cohomology`. The
vector space is \(K\otimes_{\mathcal O}\varprojlim_n H^i(X,S_n)\).
Properness of \(X\) identifies ordinary cohomology and cohomology with
compact support.

`fixedPoints` consists of the \(\Omega\)-points \(y\) of the geometric
correspondence for which \(c_1'(y)=F^j(c_2'(y))\). `localOperator` uses
this equality to identify the two inverse images, applies the Frobenius
structure at \(c_2'(y)\), and then applies \(v'\) at \(y\). Sections of
the pullback to \(\operatorname{Spec}\Omega\) give the geometric stalk at
\(c_1'(y)\) at each level. `fixedPointSum` adds the traces on the scalar
extensions of the inverse limits of these stalks, with one term per fixed point.
The fixed-point intersection is transverse because \(dF^j=0\) for \(j>0\)
and \(dc_1'\) is an isomorphism at a geometric point.

For every \(j>0\), the proposition asserts finite-dimensionality in every
cohomological degree, finiteness of `fixedPoints`, and vanishing from some
degree \(N\) onward. It equates the alternating sum of the global traces in
degrees \(0\) through \(N-1\) to `fixedPointSum`.

## Sources

- P. Deligne, *Cohomologie étale* (SGA 4½), Lecture Notes in Mathematics
  569 (1977), Rapport sur la formule des traces, §§2.10–2.11, printed
  pp. 84–85, and Théorème 3.2 and Remarques 3.6 and 3.8 A, printed
  pp. 86–88. These give the λ-adic cohomology convention, the Frobenius
  formula, and its relation to the proper Lefschetz–Verdier formula.
  `deligne-1977-sga4-half-cohomologie-etale`.
  [SGA 4½](https://link.springer.com/book/10.1007/BFb0091516)
- R. E. Kottwitz, *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. 5 (1992), printed pp. 375–376, applies the formula
  to Frobenius composed with a Hecke correspondence and uses the trace
  on the common stalk. `kottwitz-1992-points-shimura-finite-fields`.
  [Kottwitz's article](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
- Y. Varshavsky, *Lefschetz–Verdier trace formula and a generalization of
  a theorem of Fujiwara*, Geom. Funct. Anal. 17 (2007), Theorems 2.1.3
  and 2.3.2 and §2.2, printed pp. 17–21 in the retained arXiv version.
  In that paper the twisted leg is numbered first and the trace leg
  second. With the full proper scheme as the open set in Theorem 2.3.2,
  the finite étale trace leg has ramification degree one, so
  \(q^j>1\) meets the bound for every \(j>0\). This gives finiteness of the
  fixed-point set and the naive stalk traces used here.
  `varshavsky-2005-lefschetz-verdier-arxiv-v2`.
  [Varshavsky's preprint](https://arxiv.org/abs/math/0505564v2)
