# Tempered restriction and inflation for local GL parameters

`Langlands.Endoscopy.Parameter.temperedSpecialization` proves
[`TemperedSpecializationStatement`](TemperedSpecializationStatement.md) directly
from the [local parameter definitions](LocalGL.md). The argument works for
both place types and every dimension. It compares homomorphisms on representatives.

## Restriction

Let $x$ be in the L-source, with Weil projection $w$. For the supplied norm
$\nu$, the Arthur coordinate in `associatedHom` is
$a=\operatorname{diag}(\sqrt{\nu(w)},1/\sqrt{\nu(w)})$, using the positive
square root. If $\psi$ is tempered, then

$$
\psi(x,a)=\psi((x,1)(1,a))=\psi(x,1)\psi(1,a)=\psi(x,1).
$$

This proves equality with `restrictHom` by extensionality. In particular the
Deligne coordinate of $x$, when present, stays fixed.

For each matrix entry, `AlgebraicA.restrictHom` takes its joint polynomial
and substitutes the corresponding entries of the identity matrix for the
Arthur variables (tagged `true`). The Deligne variables (tagged `false`)
become the variables of the new polynomial. By `MvPolynomial.eval_assoc`,
evaluating this polynomial at the entries of $d$ gives the original evaluation
at `jointEntries d 1`. This proves the L-algebraicity condition. The Weil map
is still $w\mapsto\psi(\operatorname{weilIn}(w),1)$, so its semisimplicity,
continuity and compact image closure supply the remaining L-conditions and
temperedness.

## Inflation

For a tempered L-representative $\varphi$, define the inflated map by
$(x,a)\mapsto\varphi(x)$. Its Weil map is unchanged, including the compact
closure supplied by `TemperedL`. In `AlgebraicL.inflateHom` each polynomial
variable $v$ is renamed to $(\mathrm{false},v)$. By `MvPolynomial.eval_rename`
the resulting evaluation at `jointEntries d a` is the old evaluation at the
entries of $d$ for every $a$. Both polynomial arguments also work at infinity,
where `deligneIn` is trivial. Finally the inflated map sends $(1,a)$ to
$\varphi(1)=1$, and evaluating it on the prescribed norm diagonal recovers
$\varphi$ by definition.
