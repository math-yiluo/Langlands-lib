# Arthur's differential equations for weighted orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.1.2, printed pp. 983–985 (source `moeglin-waldspurger-2016-twisted-stabilization-2`).
Let \(\tilde M\) be a Levi space of \(\tilde G\) over \(\mathbb R\) and \(\tilde T\) a maximal
twisted torus of \(\tilde M\), with \(\omega\) trivial on \(T(\mathbb R)^\theta\). Results of
Arthur, cited in MW as [9] proposition 11.1 and [17] §1, give a unique linear map
\(z\mapsto\delta^{\tilde G}_{\tilde M}(z)\) from \(\mathfrak Z(G)\) to the algebra
\(\mathrm{Diff}^\infty(\tilde T_{\tilde G\text{-reg}}(\mathbb R))^{\omega\text{-inv}}\) of
differential operators with smooth coefficients such that, for every test \(f\) and every
\(\gamma\in\tilde T_{\tilde G\text{-reg}}(\mathbb R)\),
\[
(1)\qquad I^{\tilde G}_{\tilde M}(\gamma,\omega,zf)=\sum_{\tilde L\in\mathcal L(\tilde M)}
  \delta^{\tilde L}_{\tilde M}(\gamma,z_{\tilde L})\,I^{\tilde G}_{\tilde L}(\gamma,\omega,f).
\]
MW then record (2), \(\delta^{\tilde G}_{\tilde G}(\gamma,z)=\partial_{z_T}\) (Arthur [9]
lemma 12.4), and prove (3),
\[
\delta^{\tilde G}_{\tilde M}(zz')=\sum_{\tilde L\in\mathcal L(\tilde M)}
  \delta^{\tilde L}_{\tilde M}(z_{\tilde L})\circ\delta^{\tilde G}_{\tilde L}(z').
\]

This module states uniqueness, (2) and (3) for any family of operators that solves the
equations (1). The weighted orbital integrals, the operators and the action of the
centres are data. The file does not construct the operators and does not prove Arthur's
existence theorem; a solution of (1) is a hypothesis of each statement.

## The data

A `DifferentialSystem` consists of the following, with all functions and operators restricted
to \(\tilde T_{\tilde G\text{-reg}}(\mathbb R)\):

* `Levi`, the finite set \(\mathcal L(\tilde M)\) ordered by inclusion;
* `Sym`, a commutative \(\mathbb C\)-algebra standing for \(\mathrm{Sym}(\mathfrak t)=\mathfrak Z(T)\),
  and for each `L` a subalgebra `centre L`, the image of \(\mathfrak Z(L)\) under
  \(z\mapsto z_T\) (the invariants of the Weyl group of \(L\)). For `L ≤ L'` the field
  `centre_anti` gives `centre L' ≤ centre L`. Since \((z_{L})_T=z_T\), the
  homomorphism \(z\mapsto z_L\) from \(\mathfrak Z(L')\) to \(\mathfrak Z(L)\) is this inclusion;
* `Op`, a ring standing for \(\mathrm{Diff}^\infty(\tilde T_{\tilde G\text{-reg}}(\mathbb R))^{\omega\text{-inv}}\)
  with the composition product, and `Fun`, a module over it standing for
  \(C^\infty(\tilde T_{\tilde G\text{-reg}}(\mathbb R))^{\omega\text{-inv}}\);
* `Test L`, the tests on \(\tilde L(\mathbb R)\), a module over `centre L`;
* `integral L L' f`, the function \(\gamma\mapsto I^{\tilde L'}_{\tilde L}(\gamma,\omega,f)\) for a
  test `f` on \(\tilde L'(\mathbb R)\);
* `detects`, which says that an operator killing every `integral L L f` is zero. This is the
  property used in the proof of (3): the germs at \(\gamma\) of the orbital integrals
  \(I^{\tilde L}(\cdot,\omega,f)\) are all germs of \(\omega\)-invariant smooth functions.

`between L L'` is the finite set of `L''` with `L ≤ L'' ≤ L'`, that is
\(\mathcal L^{\tilde L'}(\tilde L)\).

`SolvesEquations δ` is (1) for every pair `L ≤ L'`, with `L'` as the ambient space and `L` as
the Levi. For `z ∈ centre L'` and a test `f` on \(\tilde L'(\mathbb R)\) it reads
\[
I^{\tilde L'}_{\tilde L}(\gamma,\omega,zf)=\sum_{L\le L''\le L'}
  \delta^{\tilde L''}_{\tilde L}(\gamma,z_{\tilde L''})\,I^{\tilde L'}_{\tilde L''}(\gamma,\omega,f).
\]
Here `δ L L'' z` stands for \(\delta^{\tilde L''}_{\tilde L}(z)\), the Levi first and the
ambient space second. Equations for all ambient spaces are needed because the proof of (3)
argues by induction on the ambient space.

## The statements

* `EquationUniquenessStatement`: two solutions of the equations agree at every pair `L ≤ L'`
  on `centre L'`.
* `EquationDiagonalStatement`: suppose the orbital integrals on \(\tilde L\) satisfy
  \(I^{\tilde L}(\gamma,\omega,zf)=\partial_{z_T}I^{\tilde L}(\gamma,\omega,f)\) for a map
  `d : Sym → Op`, standing for \(z_T\mapsto\partial_{z_T}\). Then `δ L L z = d z` for
  `z ∈ centre L`. This is (2), derived here from the equation with `L = L'`, where the sum
  has the single term `L`.
* `EquationProductStatement`: (3) for every pair `L ≤ L'` and `z, z' ∈ centre L'`, as the
  identity `δ L L' (z * z') = ∑ L'' ∈ between L L', δ L L'' z * δ L'' L' z'` in `Op`.
* `DifferentialSystemStatement` is the conjunction of the three.

## Relation to the source

The proof of (3) in MW applies (1) to \(z'f\) and then to \(f\), and regroups the double sum.
Induction gives (3) for the smaller ambient spaces. This leaves
\((\delta^{\tilde G}_{\tilde M}(zz')-\sum\ldots)\,I^{\tilde G}(\gamma,\omega,f)=0\) for every
\(f\), and the germ property gives (3). The same argument gives uniqueness. The statements here
need only the equations, the multiplicativity of the action of the centres (the module
structure of `Test L`) and the germ property. They use neither linearity of the integrals in
`f` nor linearity of `δ` in `z`.

MW also note that \(\delta^{\tilde G}_{\tilde M}(z)\) depends only on the image of \(z\) in the
quotient \(\mathfrak Z(G)_{\theta,\omega}\). The module does not state this.
