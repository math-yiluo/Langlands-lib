# Specialization and independence with prescribed Langlands–Shelstad choices

These implications isolate an existence input in Kaletha, *Rigid inner forms
of real and p-adic groups* (2016), §5.3, (5.1) and Proposition 5.6, pp. 600–602,
and §5.4, (5.10), p. 608. They concern the quasi-split comparison in the proof
of independence and its Whittaker application. They do not prove existence of
Langlands–Shelstad choices or an unconditional comparison.

## Shared hypotheses

The field is nonarchimedean local of characteristic zero. The invariant for
the canonical extension and the torus family of Theorem 4.8 agrees with the
local invariant used by the factor. The level projections are surjective.
`IsPinnedRigidDatum` fixes the realization of the refinement of `D`, including
the map `ζ` on the central subgroups and the image of $\dot s$ in the pinned
dual torus of $H$. The splittings and sections, `jH`, and the bijection `ℓ` on
cocharacter lattices are the same ones used in the Weil transfer data and
the admissibility conditions. `Weil.IsQuasiSplitTransferData` uses a continuous
dense Weil map and the torus-restricted correspondence. The absolute value
in the discriminant term is a parameter.

Each implication takes `Weil.QuasiSplitChoiceExistsStatement` as its first
input. For every maximal torus $i:T\to G$ the same `art` appearing in the
transfer data must satisfy `Weil.IsRootArtinFamily q art i`, the Artin-family
conditions on the cover datum of the roots of $(G,T)$. The existence input
then allows the following use of `IsRigidFactorTerms`.

1. Keep the two tori, their inclusions, the admissible isomorphism and the
   point of the endoscopic torus from the rigid witness. Its bijection `κ`
   onto the full centralizer is induced by the given torus inclusion. Thus
   the image $\delta$ in $G(F)$ is strongly regular. The refinement puts
   `D.s` in the range of `jH`.
2. Obtain an `IsQuasiSplitChoice` at this initial image with exactly those
   data. For the trivial twist the other rational element $\delta_0$ is
   conjugate to $\delta$ over the separable closure. The comparison requires
   transport of that same choice to $\delta_0$, as in Langlands–Shelstad,
   *On the definition of transfer factors* (1987), §3.4. This is the transport
   described in `Weil.QuasiSplitChoiceConjugateStatement`. The initial choice
   input alone does not supply the transport or the comparison of pairings.
   Only `Weil.QuasiSplitChoiceExistsStatement` is taken as an existence premise.
3. For the prime convention work with the inverse datum `D'` of
   `IsWhittakerNormalizedPrime`. Its group agrees with `D.group`, so the
   pinned sections and torus data still apply. The inverse refinement maps
   to `D'.s = D.s⁻¹` through the same `jH`. Thus the root Artin conditions
   are unchanged.

## Conclusions

`RigidFactorWeilTrivialStatement` takes `IsTransferFactorAt` for a strongly
regular matching normalizing pair with an actual admissible choice and a
nonzero factor value there. It concludes `IsRigidStableFactor`. For every
trivial-twist witness this means

$$
\Delta(\gamma,\delta_0)=\Delta(\gamma,\delta)
  \langle\operatorname{inv}(\delta,\delta_0),\dot s_{\gamma,\delta}\rangle^{-1}.
$$

`RigidWhittakerWeilTrivialStatement` takes the prime normalization of
Kottwitz–Shelstad (2012), §5.5, (5.5.2), with a nonzero scalar $\epsilon$
representing the Whittaker constant. Every value of (5.10) for the trivial
twist is the quasi-split value. In (5.10) the pairing occurs with exponent
$+1$, equivalently the exponent $-1$ of (5.1) applied to the inverse refinement.
Both trivial-twist conclusions cover all rigid witnesses, so their use as
stable-conjugacy laws does not require picking a second matching witness.

`RigidWhittakerWeilIndependenceStatement` compares any two (5.10) values for
one rigid inner twist on a pair satisfying `IsStrongRigidMatch`. This identifies
the endoscopic and quasi-split centralizers and transports the latter to the
inner form. The intended reduction uses the preceding stable-conjugacy law and
`RigidFactorIntrinsicIndependenceStatement` at the inverse refinement.

## Scope of the unrestricted formulations

The hypotheses of `RigidFactorTrivialStatement`, `RigidWhittakerTrivialStatement`
and `RigidWhittakerIndependenceStatement` include the unqualified
`TransferFactor.IsQuasiSplitTransferData`. Its unrestricted correspondence
makes all three implications vacuous. For instance the test group $\mu_4$
has zero cocharacter lattice, so the pairing is trivial there, while the
orbit condition can give a nontrivial value at $-1$. See the scope sections of
[ToralRelativeStatements](../TransferFactor/ToralRelativeStatements.md) and
[WeilRelativeStatements](../TransferFactor/WeilRelativeStatements.md).
The two rigid invariance statements do not use this hypothesis. Intrinsic
independence has a separate geometric formulation in
[IntrinsicIndependenceStatement](IntrinsicIndependenceStatement.md).
