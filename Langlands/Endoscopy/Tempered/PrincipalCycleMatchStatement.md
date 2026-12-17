# The principal match on a cycle of GL blocks

`Langlands.Endoscopy.Tempered.PrincipalCycleMatchStatement` combines two
statements of the module family `Langlands.Endoscopy.Tempered` into the input
needed for a cycle of identical twisted GL blocks:

* `PrincipalBlockStatement` (a GL block whose representation is the twisted GL
  lift of a tempered classical key `x` of the same degree, with the principal
  endoscopic datum), and
* `CycleExtensionStatement` (a cycle of `m + 1` copies of one block, rotated
  and twisted on the last copy).

The proposition has the form

$$
\texttt{PrincipalBlockStatement}\ \to\ \texttt{CycleExtensionStatement}\ \to\ (\ldots),
$$

so it is a reduction: it proves nothing about either input and holds for all
universe levels at once.

## Hypotheses

After the two input statements come the hypotheses of `PrincipalBlockStatement`,
verbatim, with two additions.

1. **Principal transfer existence at `x`.** Every Schwartz–Bruhat function `φ` on
   the twisted GL chart `(D.gl x).glGroup.X` has a principal transfer:
   some connected test `h` on the classical group of `x` with
   `(D.gl x).matching (D.gl x).principal φ h`. In Arthur's notation
   (*The endoscopic classification of representations*, §2.1, the transfer
   $\tilde f\mapsto \tilde f^G$ for $G\in\tilde{\mathcal E}_{\rm sim}(N)$) this
   is the existence of the transfer of $\tilde f$ to the principal datum. The
   Library's `PrincipalData` treats `matching` as abstract data, so here it is
   a hypothesis.
2. **A second-countable topology on `GeneralLinear n E`.** `CycleExtensionStatement`
   quantifies over second-countable groups. A nonarchimedean local field has
   this property, and so does `GL(n, E)`.

Finally a cycle length `m + 1` and the automorphism `η` of
`Fin (m + 1) → GeneralLinear n E` are given, with

$$
\eta(g)_j=\begin{cases}\tilde\theta\bigl(g_{j+1}\bigr) & j=m,\\ g_{j+1} & j<m,\end{cases}
$$

where indices are read modulo $m+1$ through `finRotate` and
$\tilde\theta=$ `glTwist σ n hσ`. This is the same `η` as in
`CycleExtensionStatement` with `θ := glTwist σ n hσ`.

## Conclusion

There is an extension `A : Extension (glTwist σ n hσ) π` such that:

* `A (q y) = q (T.op y)` for the Whittaker twist `T` of the standard module `I`
  and the surjection `q : I → π`, and every Whittaker functional on `π` is fixed
  by `A`. These clauses are the normalization clauses of `PrincipalBlockStatement`.
* `PrincipalMatch D x α` is **total**: every test `f` has some value `z`.
* `PrincipalMatch D x α` is **exact**: `PrincipalMatch D x α f z` implies
  `twistedDistribution μ π ha A f = z`.
* On the external tensor product `τ` of `m + 1` copies of `π`, with measure
  `ν = Measure.pi (fun _ => μ)`, there is an extension `A' : Extension η τ`.
  It acts on pure tensors by rotating them and applying `A` to the last factor.
  The relation `CycleMatch μ m (PrincipalMatch D x α)` is total, and
  `CycleMatch μ m (PrincipalMatch D x α) f z` implies
  `twistedDistribution ν τ hτ A' f = z`.

The second and third points are the two single-factor hypotheses
`∀ f, ∃ z, Match f z` and `∀ f z, Match f z → twistedDistribution … = z`
of `CycleExtensionStatement`, with `Match := PrincipalMatch D x α`.

## Scope

The principal datum is the simple twisted endoscopic datum of $\mathrm{GL}(n,E)$
through which the parameter of `x` factors. A semisimple twisted centralizer element
$s\tilde\theta$ of an irreducible conjugate-self-dual parameter always gives
this datum, because by Schur's lemma $(s\tilde\theta)^2$ is a central sign
(Arthur, §1.2, and Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, §2.2). For a reducible parameter, $(s\tilde\theta)^2$ can have both eigenvalues
$\pm1$ (a composite datum) or eigenvalues $\lambda\ne\pm1$ (a nonelliptic
datum). This statement covers neither case.

## Provenance

This is a derived statement. It combines the conclusion of
`PrincipalBlockStatement` with the last clause of `CycleExtensionStatement`,
taken at `G := GeneralLinear n E`, `ρ := π`, `θ := glTwist σ n hσ`, `T := A` and
`Match := PrincipalMatch D x α`, and it adds totality of the match from transfer
existence. The mathematical setting is the tempered Levi calculation in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3), Appendix D.2.
There a negative signed cycle of GL blocks descends to a single twisted trace,
and the twisted character identity is Arthur's Theorem 2.2.1(a) for the simple
datum (*The endoscopic classification of representations*, §2.2).
