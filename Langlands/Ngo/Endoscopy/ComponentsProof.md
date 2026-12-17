# The component homomorphism of the extended centralizer

`Langlands.Ngo.dualComponents` proves `DualComponentsStatement` of
[`Components`](Components.md). Let $Z$ be the full extended centralizer of
$\kappa$, and $R\subset Z$ the image of $\widehat H(\mathbb C)$ under the given
neutral embedding $i$. For every compatible extended normalizer quotient $q$,
the homomorphism $\pi:Z\to\mathrm{KappaPi0}$ has kernel $R$. It sends every
normalizer lift of $\theta(p)$ in $Z$ to $p$. In particular,
`IsDualComponentQuotient.equiv` gives the isomorphism on $Z/R$.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.8 and the proof of
Lemma 1.9.1, pp. 17–18 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`), uses
the component group for the full outer action. The argument here adapts the
normalizer and positive representative argument of Ngô, *Fibration de Hitchin
et endoscopie*, Lemma 10.1, p. 46 (`ngo-2006-hitchin-endoscopie-v4`, SHA-256
`68b4e4b2514320310a851e135ef65076ef255e00076563e86bd3d4c59fdb0bce`). That
passage treats finite-order $\kappa$ and uses a geometric outer action. The
construction below allows arbitrary $\kappa$ and all based automorphisms.
The theorem takes the induced base as in §1.8. Once $i$ and $q$ are supplied,
the argument only needs that the chosen base is a base of the selected datum.

## Finding a positive representative

[`NeutralConjugation`](NeutralConjugation.md) proves that $R$ is normal and
that conjugation by $z\in Z$ restricts to an automorphism $E$ of $\widehat H$.
By `SplitPinning.exists_inner_comp_based`, postcomposition by conjugation by
some $x\in\widehat H(\mathbb C)$ makes $E$ preserve the torus and induce a
based automorphism on the pinned root datum. The inverse torus map acts on
characters as the weight map of this automorphism. Since characters separate
torus maps, its torus action agrees with that of the pinned lift. Transport by
`splitOuterEquiv` and `flipBased` expresses the action on points as `dualAction`
for a based automorphism $a$ of the endoscopic datum.

Thus $n=i(x)z$ lies in the same coset as $z$ and normalizes the common torus.
It centralizes $\kappa$, so $q(n)$ belongs to the extended Weyl stabilizer.
Its restriction to the endoscopic datum acts on all complex torus points as
$a$. To see that this determines the automorphism, `dualAction_faithful` uses
`hom_ext_rationalPoints` on the smooth split complex torus. Equality of the
torus morphisms gives equality on characters of their inverses, hence equality
on the full dual weight lattice. It follows that $q(n)=\theta(p)$ for a
base-preserving element $p$.

## Uniqueness and the kernel

Suppose $n=i(x)\in R$ and $q(n)=\theta(p)$. Cancel $i$ in the conjugation
formula on torus points. The action of $x$ on the torus of $\widehat H$ agrees
with the pinned lift of $o_H(p)$. Again `hom_ext_rationalPoints` turns this
into a torus inclusion square. By `exists_weyl_of_isNormalizingPoint` the
induced character action is Weyl, so `SplitPinning.eq_one_of_weyl_of_based`
gives $o_H(p)=1$. The outer coordinate of $q(n)$ is also trivial since $n$ is
neutral. The two data share the full weight lattice, so `kappaOH_weight`
now makes the Weyl coordinate trivial as well. Hence $p=1$.

Choose a positive lift in each element's coset and assign its $p$ to that
element. Dividing two lifts from the same coset gives a neutral positive lift,
so the value is independent of the choice. Products of lifts and the identity
lift give the homomorphism laws and triviality on $R$. Conversely, if the
value is $1$, the chosen lift lies in $\ker q$, the common torus. This torus
lies in $R$ by the torus square for $i$, so the original element belongs to
$R$ too.
