# Generalized central blocks from central splittings

`generalizedCentralBlockCongr` restricts an intertwining linear equivalence
to the generalized blocks for a fixed character. The proof uses the same
enveloping algebra calculation as `TranslationEquivalence`, allowing the
two spaces to live in different universes. Both directions intertwine the
center and therefore preserve the generalized eigenspace conditions.

Suppose a central splitting as in `ZuckermanSplitting` has quotient map
$p$, section $s$ and center element $e$, and the target has scalar central
character $χ$. Then $p$ restricts to an equivalence from the generalized
$χ$-block onto the target. Indeed, the image of $s$ consists of simultaneous
eigenvectors with character $χ$, giving surjectivity. If $x$ belongs to the
block and $p(x)=0$, then $e$ acts on $x$ by zero since its action is $sp$.
But $χ(e)=1$, so some power of $e-1$ kills $x$. Induction on that power
using $(e-1)x=-x$ gives $x=0$. The restricted map retains both intertwining
identities.
