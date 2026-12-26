# Finite interpolation in a common cuspidal image

`localCuspidal` proves `LocalCuspidalStatement`. This is the finite
orbit isolation argument associated with Arthur, *The endoscopic
classification of representations*, §3.5, pp. 158–159, before (3.5.8).

Fix the image at $o$ and a function $\varphi$ in it nonzero at $o$.
Start with $(c/\varphi(o))\varphi$. Induct on the finite list, keeping
the value $c$ at $o$ and preserving zeros of $\varphi$ and all the
zeros already imposed. A new point $t$ needs attention only if it is
distinct from $o$ and $\varphi(t)\ne0$. By support it then belongs to
the same Levi. For a separating multiplier $\mu$, replace the current
function $\psi$ by
\[
  (\mu(o)-\mu(t))^{-1}(\mu\psi-\mu(t)\psi).
\]
This stays in the space and kills the value at $t$. Realization of the
final function gives a compatible family within the original bound.
It gives the required values on both the reference coordinate and the
occurrences.

For interpolation on a finite set of labels of one Levi, sum the
reference coordinates of the families for the individual labels.
Linearity follows by additivity and homogeneity of the integrated
action, composition with the lift, and the assumed operator trace
linearity on trace-class operators. For sections, use the singleton
$\{o\}$ and apply isolation to the orbit image of the finite list of
occurrences, taking $c$ to be the prescribed reference trace at $o$.
