# Change of rational splitting at a nonarchimedean place

`Weil.innerFormSplittingChange` proves
[`Weil.InnerFormSplittingChangeStatement`](RationalSplittingChange.md)
over a nonarchimedean local field of characteristic zero. It compares two
witnessed relative values at the same two strongly regular pairs for the
same inner twist. The splittings of the simply connected cover are related
by `IsSplittingConjugation`. The witnesses may use different twisting
cochains and different auxiliary choices.

This is Langlands and Shelstad, *On the definition of transfer factors*
(1987), Lemma 3.2.A in the relative product of §3.7 (pp. 22, 28 of the
retained text). The proof uses the quotient of §3.4 to compare the two
pairings directly.

## The multiplier at one torus

Open the first witness. Its relative $\Delta_{III_1}$ supplies a fixed dual
point $\kappa$ of the quotient torus $U$. For either map $l:T_{\rm sc}\to U$,
`IsSUElement` and `IsDeltaIValue` identify the pullback of $\kappa$ with the
dual point used in $\Delta_I$ by testing all cocharacters of $T_{\rm sc}$.
Write $\chi$ for the Tate–Nakayama character of $\kappa$ on $H^1(F,U)$.

The [cocycle calculation](RationalSplittingCocycle.md) supplies a lift $y$ of
$\sigma\mapsto g\sigma(g)^{-1}$ and replaces the old splitting cocycle $z$
by $zy$. The private lemma `changeValue` uses `exists_hom_hasTorusValue_iff`
for multiplicativity and `hasTorusValue_torusH1Map` for functoriality. The
new first factor therefore has value
$$
 \Delta_I^{\rm old}\,\chi(l_*[y]).
$$

## Cancellation in the relative product

Write $Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$. The local proof
`compareChoice` rebuilds each choice at the new splitting using `changeValue`.
`IsDeltaIValue.unique_of_rootDatum` identifies the new selected first factor
with the value just constructed. All other terms of $Q$ stay fixed, as does
the relative $\Delta_{III_1}$. By `RationalChange.images_eq` the two images
of the defect agree. Hence the two values of $Q$ acquire the same multiplier
in $\mathbb C^\times$, which cancels in their ratio. Only this unit is
cancelled.

This gives a witness for the original relative value at the new splitting.
[Fixed-splitting independence](WeilInnerIndependenceProof.md), in the form
`Weil.Inner.independence`, now compares it to the second witness. This step
allows even the presentation of $U$ to change. The argument needs no separate
use of `IsBaseChangePointIso` and makes no assertion about the value of an
absolute factor.
