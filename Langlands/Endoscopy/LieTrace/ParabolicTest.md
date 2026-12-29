# Common periods for the parabolic test integral

In III.3(f) of Waldspurger, *Une formule des traces locale pour les
algèbres de Lie p-adiques* (1995), p. 50, the conjugation formula uses
the test
\[
 f_{Q,x}(Y)=\int_{K\times\mathfrak n_Q}
      f\bigl(\operatorname{Ad}(k^{-1})(Y+N)\bigr)v'_Q(kx)\,dk\,dN .
\]
In IV.5, p. 59, the argument needs a period for the resulting test
that works uniformly in the conjugating element. `ParabolicTestStatement`
extracts these analytic facts from the formula.

Write \(V\) for the ambient Lie algebra, \(Y\) for the Levi space and
\(N\) for the radical space. The hypotheses retain the closed additive
embedding \(c:Y\times N\to V\), the compact parameter space \(K\), and
the additive automorphisms \(s_k\) of \(V\). Both the action and its
inverse vary continuously. The measure on \(K\times N\) can be any
measure finite on compact sets with measurable open sets. For every
family of locally constant weights \(w_x(k)\), the integral with
argument \(s_k(c(y,n))\) and weight \(w_x(k)\) converges absolutely
at each \(y\) and defines a linear map of Schwartz–Bruhat test spaces.

`UniformTestPeriods` says that each open additive source period \(L\)
gives one open target period \(M\) valid for every \(x\) and every
\(L\)-invariant test. Indeed, \(M\) can be taken to consist of the
\(t\) for which \(s_k(c(t,0))\in L\) for all \(k\in K\).
This condition involves neither the weights nor the test support.
The equality between conjugated distributions and the sum of lower
orbital integrals in III.3(f) is a separate assertion.
