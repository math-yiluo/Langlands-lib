# Global equivalence and localization of outer automorphisms

Use the global matrix data of `Langlands.Endoscopy.Data.Localization` for a
fixed family of continuous maps $f_i:W_i\to W$ and a prescribed cocycle $a$.
The definitions below are in `Langlands.Endoscopy.Data.GlobalEndoscopicDatum`.
They apply to ordinary and twisted data.

## Equivalence

For $D,E$ with the same prescribed local classes, `IsEquivalence D E x` requires
$x\in\widehat G$ and
\[
  (x,1)\mathcal D(x,1)^{-1}=\mathcal E,\qquad
  x\tilde s_D x^{-1}=z\tilde s_E\quad(z\in Z(\widehat G)).
\]
Here $\mathcal D,\mathcal E$ denote the global subgroups. The actual cocycles
stored with them may differ. The definition uses the global version of
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §2.1,
(2.1.4a)–(2.1.6), in the matrix model of `Langlands.Endoscopy.Data.Basic`.
The identity, inverse and composition laws follow by conjugation and the
centrality of $z$. Consequently existence of a single such $x$ defines the
relation `Equivalent` of `equivalenceSetoid`.

`IsEquivalence.localize` uses the same $x$ at every index. Indeed the map
$(g,w_i)\mapsto(g,f_i(w_i))$ takes $(x,1)$ to $(x,1)$, so taking inverse
images commutes with conjugation by that element. The ambient dual group and
its centre are unchanged. Thus `Equivalent.localize` also holds. This is a
one-way implication and imposes no surjectivity condition on the Weil maps.

## Automorphisms

For $D=E$ the condition on $x$ is precisely $x\in D.\mathrm{datum}.\mathrm{aut}$.
Hence `localizeAut` is the inclusion into the automorphism group at $i$.
For the quotient of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.1.5, pp. 8–9, the kernel consists of automorphisms
acting on the endoscopic dual group by inner automorphisms. This is the kernel
of the action in Kottwitz–Shelstad (2.1.8).

The dual group of the localized datum equals the original dual group.
Thus the same element implements the inner action in either direction, giving
`comap_outKernel`. The inclusion descends to `localizeOut`, represented on
cosets by `localizeOut_mk`. The kernel formula for a quotient homomorphism
now gives the image of the global kernel in its own quotient, which is
trivial. This proves `localizeOut_injective`. No hypothesis of local
ellipticity is involved.
