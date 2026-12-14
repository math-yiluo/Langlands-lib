# Local square classes and weak approximation

Let $T$ be a number field and $v$ a finite place of $\mathbb Q$. For a unit $a$ of $\mathbb Q_v\otimes_{\mathbb Q}T$, `VirtualAway.localSquare` gives $b\in T^\times$ and a unit $z$ of this tensor algebra such that $1\otimes b=az^2$.

This is the approximation step for choosing representatives of local polarization changes in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1. A square in the fixed field is a conjugate product in its quadratic extension.

The completed tensor comparison identifies the algebra with the finite product of the completions $T_q$ over $v$. For any nonzero $a_q$, the function $z\mapsto a_q z^2$ has nonzero strict derivative at one. Hence its values on nonzero arguments contain a neighborhood of $a_q$. The inverse function theorem applies also at residue characteristic two because the completion has characteristic zero. Intersect the coordinate conditions and apply `denseRange_finiteAbove` to obtain $b$. Each local square root is nonzero, so they determine a single unit under the tensor comparison, and the coordinate identities imply $b\ne 0$.
