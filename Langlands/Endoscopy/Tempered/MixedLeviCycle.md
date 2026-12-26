# Passing from a fixed Levi class to each cycle

The theorem `mixedLeviCycle` proves `MixedLeviCycleStatement`. The proof
separates the use of fixedness of the whole Levi class (AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*, §1.7)
from the use of the single-block identity (§1.10 and Lemma 6.3.1). It
imports the proof `mixedCycle` of `MixedCycleStatement` from the module
`Langlands.Endoscopy.Tempered.MixedCycle`.

## Forward extensions of every factor

An `Extension θ ρ` is an equivalence of `ρ` with `ρ ∘ θ`, that is, a linear
isomorphism \(A\) with \(A\,\rho(g) = \rho(\theta g)\,A\). Let
\(A\colon \pi\circ s^{-1}\simeq\pi\) be the given equivalence. Its intertwining
equation evaluated at \(s h\) reads \(A\,\pi(h)=\pi(s h)\,A\), so the same
linear map is an extension of \(\pi\) for \(s\).

The private lemma `transport` conjugates such an extension by an equivalence
\(e\colon \pi\simeq R\circ\alpha\), where \(\alpha\) is a group isomorphism:
the map \(e A e^{-1}\) intertwines \(R\) with any representation \(R'\) that
satisfies \(R'(\alpha h)=R(\alpha(s h))\). Every element of the target group
is of the form \(\alpha h\), so this is an equivalence \(R\simeq R'\). With
\(R\) the external product of the \(\rho_j\) and \(R'\) the external product
of the \(\rho_j\circ\theta_j\), the hypothesis
\(\alpha(s h)_j=\theta_j(\alpha(h)_j)\) gives the required identity.

Each \(\rho_j\circ\theta_j\) is irreducible because \(\theta_j\) is
surjective (`Induction.isIrreducible_comp_of_surjective`). Applying
`WeylBranchPieces.IsSubquotient.of_equiv` to the equivalence of external
products exhibits the twisted product as a subquotient of the original one.
Then `FiniteTensor.isSubquotient_factor_of_external` makes
\(\rho_j\circ\theta_j\) a subquotient of \(\rho_j\) for every \(j\). Both being
irreducible, `CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient`
turns this into an equivalence \(\rho_j\simeq\rho_j\circ\theta_j\), which is
the forward extension. No Whittaker functional or character enters this part.

## The chosen general linear cycle

Fix \(j\) and the chart \(\beta\colon H_j\simeq\prod_{k\le m}\mathrm{GL}_n(E)\).
Put \(\eta=\beta\,\theta_j\,\beta^{-1}\). The chart hypothesis on \(\beta\)
says exactly that \(\eta\) rotates the coordinates with the cycle twist at the
last output, which is the form required by `MixedCycleStatement`.

The private definition `pullback` turns the given equivalence
\(\rho_j\circ\beta^{-1}\simeq\bigotimes_k\tau_k\) into an equivalence
\(\rho_j\simeq(\bigotimes_k\tau_k)\circ\beta\). Applying `transport` to it
and to the forward extension of \(\rho_j\) from the first part, with
\(R'=(\bigotimes_k\tau_k)\circ\eta\), gives an extension of the external
product \(\bigotimes_k\tau_k\) for \(\eta\). Then `mixedCycle` supplies the
strict bound \(n<\deg G\) and an equivalence
\(\bigotimes_k\tau_k\simeq\tau_0^{\otimes(m+1)}\). Composed with the chart
equivalence it gives the repeated-factor equivalence of the statement.

## The predicate `IsGLCycle`

For the last assertion the witnesses of `IsGLCycle` are taken as follows. The
measure is \(\mu\), the chart is \(\beta\), the slot representation is
\(\tau_0\) with its admissibility, and the subgroup, character and
functional are \(U\), \(\chi\) and \(\ell_0\).

* The extension of \(\tau_0\) for the cycle twist comes from
  `extension_of_blockCharacterSource`, applied to the hypothesis
  `IsBlockCharacterSource` on the first slot, with lower-degree ECR1. The
  same theorem gives the identity for zero sign, invariance of \(\ell_0\),
  totality of `Single` and the twisted character values.
* The axis of slot \(k\) is the given lift `axis` composed with the
  single-coordinate inclusion of \(U\) into `cycleSubgroup U m`; its
  membership is `mulSingle_mem_cycleSubgroup`. Its image under \(\beta\) is
  the single-coordinate element by the hypothesis on `axis`, and its
  character value is \(\chi(u)\) by the hypothesis on \(\psi\) and
  `cycleCharacter_mulSingle`.
* \(\ell_0\neq0\) follows from the nonvanishing of its value, and every
  functional is a multiple of \(\ell_0\) because the space of functionals has
  dimension one (`finrank_eq_one_iff_of_nonzero'`).
* Applying `pullback` to the repeated-factor equivalence gives the required
  equivalence of \(\rho_j\) with \(\tau_0^{\otimes(m+1)}\circ\beta\).
* The measure identity, the rotation formula for \(\theta_j\) in the chart and
  the description of `Match` are the stated hypotheses.
