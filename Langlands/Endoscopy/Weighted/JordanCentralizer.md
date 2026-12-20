# The connected centralizer of the twisted point

At the start of the proof of §4.4 on p. 145 of *À propos du lemme
fondamental pondéré tordu*, Waldspurger identifies $G_\delta$ with
$G_X$. The latter centralizer is taken in the connected group of the
prime-to-$p$ part. The equality concerns the neutral components.

`JordanCentralizerStatement` uses the twisted Jordan factors
$\delta=g\xi$ and a topologically nilpotent logarithm $Y$ of $g$ in
$D=G_\xi$. The algebraic automorphisms inducing the actions of $\xi$
and $\delta$ on rational points are $\alpha$ and $\beta$. The two full
groups to be compared are the fixed group of $\beta$ in $G$ and the
centralizer of $Y$ in $D$. `HasSmoothClosedPresentation` means that a
smooth affine group represents the indicated functor by a closed
immersion. The statement asserts such presentations exist for both.

For any smooth affine representatives $A$ and $C$, the images of $A^0$
and $C^0$ in $G$ agree as subgroup functors. This version does not
require regularity. When $C$ is connected, in particular when the full
Lie centralizer is a torus, the image of $A^0(F)$ is exactly the image
of the adjoint stabilizer of $Y$ in $D(F)$. The statement makes no
connectedness claim about the full twisted centralizer $A$.
