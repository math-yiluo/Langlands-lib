# The positive Weyl cocycle at the rational unitary identity

`UnitaryActionStatement` specializes Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VII.1.1–2, pp. 749–752,
especially VII.1.2 (2). Its input `PrenormParameters.UnitaryParametersStatement`
identifies the ordinary parameter for the transporter in `UnitaryChart`
by the positive `Readout` and evaluates `chiOrd` on the stable class of
`unitaryPoint C`. Here the frame is any `Diagonal` of `UnitaryFrame`.
The new assertion computes the representative, including its Weyl action
on the **entire** torus of coinvariants.

Use the notation $q=d$, $z=z_\sigma=\operatorname{shift}(\lambda,\sigma)$
in the pinned chart. Put $e=0$ on $\Gamma_{\mathbb Q(i)}$ and $e=1$ on
its other coset, as detected by the action on $i=\lambda^2$. Write $M$
for `middle`, the matrix of $(23)$ with indices starting at one. The
condition `Chart.lift` uses
\[
 n=bM^e,\qquad b^2=(-1)^e z.
\]
Indeed the pinned action on $d$ gives $(-1)^e d$, and $dJ=S$.
Consequently $n\,\sigma(q)J n^t=zS$. Also $z^2=(-1)^e$ gives
$\det n=b^4(-1)^e=1$. The scalar only affects the twisted congruence.
On the diagonal torus, conjugation by $M$ interchanges the two middle
entries and therefore the products $(a,b)$ of `UnitaryFrame`. In these
product coordinates the point is $(-1,1)$, and swapping the two entries
gives the required translate by $(-1,-1)$ on the outer coset.

`Diagonal.realizes` requires these lifts to induce the actual Weyl
cocycle of the positive `MW.Parameter`, to preserve the induced chamber
in the sense of `MW.Frame.Based`, and to differ from the translated
cochain by an element of the connected centralizer. The last requirement
identifies the relevant ordinary prenorm. The uniqueness concerns the
parameter for the specified transporter, leaving the scalar lifts free.
The class equality uses the rational identity even though its translated
point lies outside the special locus.
