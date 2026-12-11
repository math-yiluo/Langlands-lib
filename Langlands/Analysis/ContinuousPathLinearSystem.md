# Linear integral equations on the unit interval

The operator `linearPathIntegral B` sends a continuous path \(f\) to
\[
  t\longmapsto \int_0^t B(s) f(s)\,ds,
\]
where \(B\) is a continuous path of bounded complex-linear endomorphisms
of a complex Banach space. It is bounded and linear in each path. The
estimate for its \(n\)-th power at time \(t\) is
\(\|B\|^n t^n \|f\|/n!\). The proof integrates the preceding bound at
each induction step.

The series of powers therefore converges in operator norm. The
geometric sum identities show that it inverts one minus the
integration operator. For a fixed initial value \(v\),
`eq_linearPathSolution_iff` characterizes the unique path \(f\) satisfying
\(f(t)=v+\int_0^t B(s)f(s)\,ds\).
`differentiable_linearPathSolution` uses holomorphic inversion on the
units of the Banach algebra of path endomorphisms to prove complex
differentiability of the solution with respect to the coefficient path.

This is the straight-path integral construction behind continuation of
solutions of linear differential systems. The application to chamber
equations follows the continuation step in Casselman and Miličić,
*Asymptotic Behavior of Matrix Coefficients of Admissible Representations*,
Duke Math. J. 49 (1982), 869–930, §5 and Appendix A.1.
