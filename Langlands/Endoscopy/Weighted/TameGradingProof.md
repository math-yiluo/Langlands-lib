# Existence of the tame grading

`Langlands.Endoscopy.Weighted.tameGrading` proves `TameGradingStatement`
from [TameGrading](TameGrading.md): for every nonarchimedean local field
$F$, finite field $k$, `A : FieldFrame k F` and `B : TameFrame A`, the
type `TameGrading B` is inhabited. The witness is `TameFrame.tameGrading B`,
built from the valuation and leading-term lemmas of
[TameStage](TameStage.md). Notation: $\Omega$ is the separable closure of
$F$, $U$ the maximal unramified extension `inertiaFixedField F`, $\nu$ the
normalized additive valuation
`LocalField.algebraicExtensionAddValuation F (SeparableClosure F)`,
$K$ the field `B.tameField`, and $p=\operatorname{char}k$.

## Rational valuation

`ratToRealTop` is `WithTop.map (fun t : ℚ => (t : ℝ))`, the map from
`WithTop ℚ` to `WithTop ℝ` used in the field `val_eq` of `TameGrading`. It
is injective, reflects and preserves `≤` and `<`, and commutes with `+` and
`min` (`ratToRealTop_injective`, `ratToRealTop_le_iff`,
`ratToRealTop_lt_iff`, `ratToRealTop_add`, `ratToRealTop_min`).

`TameFrame.ratValue` sends $0$ to $\top$ and a nonzero $x\in K$ to the
rational number $q$ chosen by `TameFrame.exists_rat_addValuation`, so that
`ratToRealTop (ratValue x) = ν x` (`TameFrame.ratToRealTop_ratValue`), and
a finite value has denominator prime to $p$ (`TameFrame.ratValue_tame`).
The axioms of an additive valuation for `ratValue` follow from those of
$\nu$ by injectivity and order reflection of `ratToRealTop`; this gives
`TameFrame.tameValuation : AddValuation K (WithTop ℚ)`, built with
`AddValuation.of`. This is the exact spectral valuation of $\Omega$
restricted to $K$, with $\nu(\pi)=1$.

## Pieces and graded reductions

`TameFrame.tamePiece r` is the additive subgroup
$\{x\in K : r\le\nu(x)\}$. For $r$ with $p\nmid\operatorname{den}(r)$,
`B.power r hr` is $\pi_{\operatorname{den} r}^{\operatorname{num} r}$; it
is nonzero and has value $r$ (`TameFrame.addValuation_power`, from
`addValuation_zpow` and $\nu(\pi_e)=1/e$). Hence for $x$ in the piece of
degree $r$, $x/\pi^r$ is integral in $\Omega$
(`TameFrame.div_power_mem`).

`TameFrame.exists_residue_lift`: for an integral $y\in K$, the residue of
$y$ in the residue field of $\Omega$ is the image under
`fixedFieldResidueInclusion F` of a residue of `fixedFieldIntegers F`. If
$\nu(y)>0$ the residue is zero. Otherwise $\nu(y)=0$, and
`TameFrame.exists_unramified_of_addValuation_eq_zero` gives $c\in U$ with
$\nu(c)=0$ and $\nu(y-c)>0$, so $y$ and $c$ have the same residue.

`TameFrame.leadingResidue` chooses this residue for $y=x/\pi^r$. Since
`fixedFieldResidueInclusion F` is injective, it is additive in $x$
(`TameFrame.leadingResidue_add`), and `TameFrame.tameReduce` composes it
with `B.residue` to get an additive map from the piece of degree $r$ to
$\overline k$. It vanishes exactly when the residue of $x/\pi^r$ vanishes,
that is when $\nu(x/\pi^r)>0$, that is when $r<\nu(x)$
(`TameFrame.tameReduce_eq_zero_iff`).

`TameFrame.reduceAt r` is `tameReduce` when $p\nmid\operatorname{den}(r)$
and $0$ otherwise. In the second case every $x$ in the piece has
$r<\nu(x)$, because $\nu(x)=r$ would make the denominator of $r$ prime to
$p$; so the kernel condition of `GradedField` holds in all degrees.
`TameFrame.tameGradedField` assembles the graded field; its `tame` field
uses `TameFrame.ratValue_tame` and $\operatorname{char}\overline k=
\operatorname{char}k$ (`Algebra.ringChar_eq`).

The field `reduce_eq` of `TameGrading` (`TameFrame.reduce_eq`) is the
defining property of `leadingResidue`: the residue of $x/\pi^r$ in
$\Omega$ is the image of `B.residue.symm (reduceAt r x)`.

## Teichmüller section and lifts

`TameFrame.teich` sends $0$ to $0$ and $z\ne0$ to the root of unity $t$ in
`fixedFieldIntegers F` chosen by `TameFrame.exists_teichmuller`, with
`B.residue (residue t) = z` and $t^{|k|^m-1}=1$ for some $m>0$
(`TameFrame.residue_teich`, `TameFrame.teich_order`).

`TameFrame.exists_lift`: for $p\nmid\operatorname{den}(r)$ and
$z\in\overline k$, the element $x=\pi^r\cdot\operatorname{teich}(z)$ lies
in $K$ (`TameFrame.power_mem` and $U\le K$) and has
$\nu(x)=r+\nu(\operatorname{teich}z)\ge r$, so it lies in the piece of
degree $r$. Then $x/\pi^r=\operatorname{teich}(z)$, so its leading residue
is the residue of $\operatorname{teich}(z)$ and `reduceAt r x = z`. This
is the field `lift_mem`.
