# Restricting smooth normalized induction to the special orthogonal group

This is the two-coset argument for AGIKMS, arXiv:2410.13504v3, §§1.2–1.3.
Write $i:H\to G$ for the open embedding in `Component`, with reflection
$\epsilon$ and automorphism $\tau$. In the orthogonal example $H$ is the full
group of special orthogonal points. Use the inversion convention of
`ArchimedeanModels`, so that the action is by left translations. For a space
$W$ of sections on $H$, `full W D` requires both
$$
 F_0(h)=F(i(h)),\qquad F_1(h)=F(\epsilon i(h))
$$
to belong to $W$. When `D = some A` there is also the equation
$F(g\epsilon)=A F(g)$. Here $A$ represents the action of the involution in
the inducing data. The reflection has order two, so characters with positive
real values such as the modulus take value one on it.

## Covariance and image

`induced` takes $W$ to be `P.normalizedInductionSmooth σ ν` on $H$.
`mem_induced_iff` identifies this definition with smoothness on $G$ along
the included one-parameter groups, the equations
$$
 F(g i(m) i(\exp X) i(n))=e^{-(\nu+\rho_P)(X)}\sigma(m^{-1}) F(g)
$$
for every $g$ and the three factors on $H$, and the extra equation if present.
The proof uses `smooth_iff` and moves the three factors into either chart.
This describes the full parabolic when the indicated factors generate its
intersection with $H$ and the extension is by $\epsilon$ if present.
No equality of the full parabolic with the induction subgroup of a parabolic
pair on $G$ is required. A single exponent describes scalar split action.
The general construction with $W$ allows different exponents on summands.

`res` is restriction in a chosen chart. `restriction` is a linear equivalence
onto `image`, whose extra equation is
$F_{1-b}(\tau h)=A F_b(h)$ for both $b$ when $A$ is specified. This follows
by moving $\epsilon$ from right to left. Gluing along the disjoint charts
proves the converse. In the absence of $\epsilon$ in the parabolic,
`independent` gives the entire product. Otherwise `graph` determines $F_1$
from $F_0$. If $A^2=1$ and $f\mapsto A\circ f\circ\tau$ preserves $W$
(`Reflection`), `stable` is an equivalence onto $W$ via $F_0$. Indeed the
pair $(f,A\circ f\circ\tau)$ satisfies both equations. `extension_other`
evaluates the inverse in the other chart. These are linear equivalences,
with no topology on $W$ needed.

## Group action

Left translations preserve `full` when $W$ is translation stable. On each
chart a translation is another chart preceded by a left translation on $H$.
Associativity preserves the extra right equation. `action` implements this
representation. Left translation by $\epsilon$ exchanges the two entries,
whereas $i(x)$ acts by $x$ and $\tau(x)$ respectively. In `res_induction`
these are precisely the two actions of `SmoothModel.Ind` for normalized
induction. In particular the first restriction intertwines the $H$-actions.
