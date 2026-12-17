# Weight filtrations under a lisse tensor factor

`Langlands.Geometry.Perverse.lisseTensorWeights` proves
[LisseTensorWeightsStatement](LisseTensorWeights.md).
The dual stalk comparison `WeilSheaf.nonempty_equiv_stalk_dual`
identifies each stalk of $L^\vee$ with the contragredient Frobenius
module. Its eigenvalues have the inverse norms, giving punctual purity
of weight $-v$.

For sheaves `tensorSheaf` restricts internal Hom from $L^\vee$ to the
constructible subcategory. This functor is exact because $L^\vee$ is
lisse. `mixed_tensorSheaf` uses `WeilSheaf.IsMixedOfWeightsAtMost.map_add`
to transport a finite filtration by punctually pure quotients. The stalk
tensor formula `WeilSheaf.IsPunctuallyPureOfWeight.tensorObj` adds $v$
to the weight of each quotient.

`WeilComplex.homologySheafTensorLisseIso` identifies the $j$-th ordinary
cohomology sheaf of $L\otimes K$ with the same exact tensor applied to
$\mathcal H^j(K)$. Thus the bound on that sheaf becomes $(w+j)+v$,
which equals $(w+v)+j$. Finally we apply the same calculation with
$L^\vee$ and use `WeilComplex.nonempty_tensorLisse_dual_iso_derivedHom`
to obtain a complex of weights at most $w-v$ representing
$R\mathcal Hom(L,K)$.
