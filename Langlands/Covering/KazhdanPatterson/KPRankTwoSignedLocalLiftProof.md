# Proof of signed local lifting

`kpRankTwoSignedLocalLift` uses the discrete-series metaplectic correspondence
as a hypothesis. It first takes a scalar character $\omega$ of the irreducible
admissible linear representation $\pi$.

The argument of `scalar_root_of_match` adapts `kpLinearRootTraceCancellation`
to a single cocycle of rank two. Local integrability and local constancy
identify `kpLinearCharacter` on the fibres of regular powers. The nonzero
matched trace gives a nonzero star transform by
`exists_rankTwo_matched_star_ne_zero`, so its weighted sum over a power fibre
is nonzero. Multiplication by $z\in\mu_n$ preserves the fibre, the star map
and the Weyl discriminant. It scales the linear character by $\omega(z)$.
Reindexing and cancellation therefore give $\omega(z)=1$.
This permits a compatible genuine central character.

* For supercuspidals, essential square-integrability and the assumed
  correspondence give a lift with linear side $\pi$.
* In the nonexceptional branch of `rankTwo_target_dichotomy`, the entire
  principal series is equivalent to $\pi$. The matched trace detects
  triviality on $\mu_n$ of both inducing characters by
  `kpRankTwoMatchedPrincipal`, so `exists_rankTwo_nonexceptional_lift` applies.
* In the exceptional branch, the parameters are $\eta|\cdot|^{\pm 1/2}$
  in some order. If $\eta$ kills $\mu_n$, the two parameters lift.
  `rankTwoExceptionalTransfer_of_specialTransfer` with
  `rankTwoSpecialTransfer_of_metaplectic` gives a lift of the corresponding
  socle, equivalent to $\pi$ by its embedding.
* Otherwise put the parameters in decreasing order. The special exact
  sequence has subobject $X$ essentially square-integrable and quotient $Z$
  equal up to equivalence to the socle for the reverse order. The embedding
  calculation gives $X$ the scalar character $\eta^2=\omega$, so it has a
  lift by the assumed correspondence. If $\pi$ is equivalent to $X$, take
  sign $1$ as above. If $\pi$ is equivalent to $Z$, the entire decreasing
  induction has zero trace on every match by `kpRankTwoMatchedPrincipal`,
  since its inducing characters agree with $\eta$ on $\mu_n$. Additivity
  of the distribution along the exact sequence makes the trace of $\pi$
  the negative of that of $X$ on every match. Take $\xi=X$ and sign $-1$.
