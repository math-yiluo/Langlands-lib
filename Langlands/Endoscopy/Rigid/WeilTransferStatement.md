# Relative identities for the rigid factors (5.1) and (5.10)

These are the relative-factor assertions from Kaletha, *Rigid inner forms of
real and p-adic groups* (2016), §5.3, Proposition 5.6, pp. 601–604, and their
application with the prime convention in §5.4, (5.10), p. 608. The relative
factor is that of Langlands–Shelstad, *On the definition of transfer factors*
(1987), §§3.4 and 3.7, in the model of `TransferFactor.InnerForm`.

## Fixed data

The statements take a nonarchimedean local field of characteristic zero with
separable closure $K$. The local invariant is the one for the given valuation,
so the family of Theorem 4.8 and the relative factor use the same invariant.
They take the canonical extension by $u$ and surjective level projections.
The topological group `WF` with its continuous dense map to the Galois group
provides the Weil data. `IsPinnedRigidDatum` realizes the given refinement with
the same splittings, torus embeddings, sections and lattice map used for
`Weil.IsQuasiSplitTransferData`. In particular the element `D.s` is the image of
$\dot s$ under the pinned map of the endoscopic group. The torus correspondence
is `Toral.IsTorusCorrespondence`, restricted to tori. The absolute value `v`
in the discriminant term is a parameter.

For the twist $(\psi,z)$ the inner-form cochain is given in the direction
$\psi^{-1}$ required by `IsInnerTwistCochain`. At each of two related pairs
`IsStrongRigidMatch` identifies the full geometric centralizers by an admissible
torus isomorphism and conjugation after $\psi^{-1}$. The two rigid values
have their own witnesses. An `IsInnerFormRelativeFactorValue` witness for $r$
supplies auxiliary choices at both initial images, an invariant quotient and
the relative $\Delta_{III_1}$ term. The identities concern such witnesses.
They require no general existence theorem for choices on prescribed embeddings
and do not assert existence of values or construct a normalizing factor.

## Two conventions

* `RigidFactorWeilTransferStatement` takes `IsTransferFactorAt` with a
  strongly regular matching normalizing pair, a nonzero value there and an
  actual `IsQuasiSplitChoice` there. For (5.1) the correction multiplies the
  quasi-split value by the **inverse** rigid pairing. If the two values are
  $v_1,v_2$ and $r$ uses `D`, then $v_1=v_2r$.
* `RigidWhittakerWeilTransferStatement` uses `IsWhittakerNormalizedPrime` with
  a nonzero scalar $\epsilon$ standing for the Whittaker normalizing constant.
  Here `D'` has the group of `D` and `D'.s = D.s⁻¹`, as in Kottwitz–Shelstad,
  *On splitting invariants and sign conventions in endoscopic transfer*
  (2012), §§5.1 and 5.5, (5.5.2). The sections still act in the same groups.
  With this convention (5.10) multiplies by the pairing itself. For its values
  $w_1,w_2$ and $r$ computed using `D'`, the identity is $w_1=w_2r$.

The second convention can also be understood by using (5.1) for the inverse
refinement. Inverting the refinement inverts its transport and hence the
pairing, cancelling the inverse in (5.1).

## Scope of the unrestricted formulations

`RigidFactorTransferStatement` and `RigidWhittakerTransferStatement` use the
unqualified `TransferFactor.IsQuasiSplitTransferData`. Its unrestricted
correspondence is inconsistent, as explained in the scope sections of
[WeilRelativeStatements](../TransferFactor/WeilRelativeStatements.md) and
[ToralRelativeStatements](../TransferFactor/ToralRelativeStatements.md).
Those two implications are vacuous. The Weil formulations here restrict
the correspondence to tori and retain the same sign conventions.
