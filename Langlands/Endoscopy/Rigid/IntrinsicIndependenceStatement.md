# Independence of the rigid factor on strongly regular matching pairs

Kaletha, *Rigid inner forms of real and p-adic groups* (2016), §5.3, pp. 600–602,
defines (5.1) for related elements and proves independence of the intermediate
quasi-split element in Proposition 5.6. `RigidFactorIntrinsicIndependenceStatement`
states this part of the proposition with the stable-conjugacy identity for the
quasi-split factor as input. The variable `gH` denotes the point of $H(F)$, after
projection from an auxiliary extension if one is used.

## The common data

`IsPinnedRigidDatum` fixes a realization of `IsRefinedEndoscopicDatum`.
In particular `refined.image` sends the given $\dot s\in Z(\widehat{\bar H})^+$
to `D.s` through `centerImage`, `pinnedCenter` and `jH`. The map `ζ` identifies
the two copies of $Z$ compatibly with the canonical central embedding.
The bijection `ℓ` on cocharacter lattices is the one whose dual identifies the
tori via `jH` and `jG`, respecting positivity as in `refined.dualTori`.
It also enters `IsAdmissibleEmbedding`.

The conditions on the two `Cover.PinnedDualGroup` realizations are the pinned
section conditions of `TransferFactor.Weil.IsQuasiSplitTransferData`, with the
embeddings `jG`, `xG`, `jH`, `xH` specified by the refinement. This fixes both
the Weil sections and the realizations they preserve. The map from the
topological group `WF` to the Galois group is continuous with dense image.
`W` in the cohomology is the separate canonical extension by $u$.

## The points and centralizers

`IsStrongRigidMatch` spells out the image condition of Langlands–Shelstad,
*On the definition of transfer factors* (1987), §1.3, in the strongly regular
case used in (5.1). For maximal tori $i_H:T_H\to H$ and $i:T\to G$ there is an
admissible isomorphism $f:T_H\to T$ and a point $d_H\in T_H(F)$ with
$i_H(d_H)=\gamma$. Put $\delta=i(f(d_H))$. For the inverse inner twist
$\psi:G'(K)\to G(K)$, some $x\in G(K)$ satisfies
$x\psi(\delta')x^{-1}=\delta$. The images of $T_H(K)$ and $T(K)$ are the full
centralizers of $\gamma$ and $\delta$, respectively. Conjugation by $x$ after
$\psi$ thus takes the centralizer of $\delta'$ onto $i(T(K))$. These are
equalities on geometric points, the convention of `IsStronglyRegularPoint`.

## The statement

Take characteristic zero, the local invariant `inv`, the canonical `W`, the
surjective level projections and the family `iotaT` of Theorem 4.8. Assume
`IsRigidStableFactor` for $\Delta$. At any such matching pair, for a fixed
rigid inner twist, two `IsRigidFactorValue` witnesses give the same complex number

$$
\Delta(\gamma,\delta)\langle\operatorname{inv}(\delta,\delta'),\dot s_{\gamma,\delta}\rangle^{-1}.
$$

The witnesses may use different intermediate elements and tori. Each witness
carries its own bijection `κ` from the torus points onto the centralizer in $G(K)$,
its own stable conjugation, and the transport of the given refinement through the
quotient torus. The matching hypothesis fixes the domain of comparison without
choosing either witness. The statement assumes neither existence of auxiliary
Langlands–Shelstad choices nor a correspondence for tori. It concerns equality
when values exist. Establishing the quasi-split stable-conjugacy identity for a
particular normalization is a separate comparison.

`RigidFactorIndependenceStatement` in `TransferFactorStatement` allows arbitrary
`ℓ` and `s` and does not require a refined datum or the endoscopic centralizer
condition. The uniqueness of the admissible identification used on pp. 600–602
cannot simply be presumed in that generality. The intrinsic statement here
includes those geometric hypotheses explicitly.
