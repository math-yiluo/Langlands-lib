# Removing the finite-place conditions

Arthur, *A stable trace formula III. Proof of the main theorems*, §§4–5,
Proposition 4.2 (p. 45), Lemma 5.1 (pp. 62–63) and Corollary 5.2 (pp. 71–73).
This module proves the algebraic implication used to pass from restricted
identities to the two-place spaces. It takes the local implication and
component information as inputs.

## The local step

Let $W$ be the subspace of global tests satisfying the identity, for
example the kernel of the difference in (4.1) or of the form in (4.2).
For fixed factors away from $v$, let $L$ be the inverse image of $W$
under insertion at $v$ in the product $p$. Write $D_v=\mathcal H_v^{00}$,
$K_v=\mathcal H_v^0$, and take `par v` to be the family of test spaces
$A=\mathcal H(\Omega_v)$ of parabolic components in the appropriate
ordinary or endoscopic basis. `RemoveAt` is the product version of the
implication $A\cap D_v\subseteq L\implies A\subseteq L$ in Lemma 5.1.

For a space $J$ of allowed local factors, `ComponentCover K J par` asks
that $J$ be spanned by $J\cap K$ and the parabolic component spaces
contained in $J$. `ComponentCover.of_decomposition` gives a sufficient
criterion. Decompose each member of $J$ into finitely many component
pieces still in $J$. For every component space $A$ require either
$A\cap J\subseteq K$ (in particular if $A$ is elliptic and $A\subseteq K$),
or that $A$ is parabolic and $A\subseteq J$. The second alternative is
important because the local implication tests **all** of $A\cap D$.
The decomposition and this compatibility with $J$ are local representation
theory inputs. Given $D\subseteq K$ and $J\cap K\subseteq L$, every such
$A\cap D$ is in $L$, so `ComponentCover.remove` gives $J\subseteq L$.

## From products to the two-place spaces

The argument permits adjoining the auxiliary unramified place of p. 72
first, even when an original factor is already parabolic. Apply
`at_auxiliary` to the enlarged product. Assume the identity on
`globalDoubleZero` as in Proposition 4.2, with `U = ⊤` in the ordinary
case and `U` the unstable subspace in the quasisplit case. The original
factors satisfy the superscript $0$ conditions away from the new place.
They must supply the two-place and `U` conditions throughout the new
component. Inserting any factor from $A\cap D_v$ now gives the restricted
identity by `mem_restricted`. The local step gives it for the unit in $A$.
To use this conclusion as `h0` below, the global identity must be compatible
with extension by the unit, as on p. 72. The existence of that place and
compatibility under extension are external to this argument.

`remove_on_product` inducts on the finite set `s` of places with the
remaining superscript $0$ condition. Fixing the other factors, it uses
`ComponentCover.remove` at one place before applying the induction
hypothesis to the rest. There is no nonemptiness requirement on `s`.
For condition (i) on p. 71 use $s=V_{\mathrm{fin}}(G,M)$.

`retain A x` means $A$ when $x\in A$ and the whole space otherwise.
For `remove_twoPlace`, take $J_v$ to retain cuspidality wherever the
original factor is $M$-cuspidal. For `remove_twoPlace_unstable`, intersect
this with the condition retaining local instability. Thus even a single
place carrying both properties keeps both. The latter result uses
`twoPlace_inf_ker` from `Langlands.Stabilization.Ordinary.UnstableProducts`
with its explicit tensor formula. In each case inclusion of the span
follows from membership of its generators. The resulting spaces are
$\mathcal H_M$ and $\mathcal H_M\cap\ker q$, respectively. An extension to
the whole test space needs the further minimal Levi argument.
