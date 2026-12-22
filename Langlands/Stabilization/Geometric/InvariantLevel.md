# The invariant coefficient at a larger set of places

Arthur, *A stable trace formula I. General expansions*, §1, pp. 22–23,
§2, pp. 30–32, and §8, (8.4), writes the invariant expansion using a
finite set $S$ containing $V$. `CoefficientCase.Enlargement` keeps the
number field, group, central torus and character fixed. It supplies the
tests, bases and coefficient families at $S$ and the indexed product
$\mu\otimes k$ with a bounded class outside $V$. `EllipticInputs` asks
for elliptic support at $S$ and the preimage condition on p. 31. In
particular $\mu\otimes k\in\Gamma_{\rm ell}(M,S,\zeta)$ requires
$\mu\in\Gamma_{\rm ell}(M,V,\zeta)$.

`OrbitalLevis.Level` uses the same $S$ for every Levi. For the full group
`fullRow` is (8.4), using the orbital integral on the supplied test. For
a proper Levi, `row` with the supplied function $r^G_M$ gives
$$
c_M(\mu,S)=\sum_{k\in K^V_{\rm ell}(M,S)}
 a^M_{\rm ell}(\mu\otimes k)r^G_M(k).
$$
The adjoint restriction in (1.9) extends this row linearly. Thus
`properRow` is
$$
\sum_{M\in\mathcal L^0}\frac{|W^M_0|}{|W^G_0|}
 \sum_\mu (\gamma_M)_\mu\,c_M(\mu,S).
$$
`WeylOrders` takes positive orders as input. The interpretations as the
actual Weyl orders, the spherical unit and the corresponding unramified
weighted orbital integrals belong to the application. No property of
their construction is encoded by the types of these parameters.

`FormulaAt` asks for (2.8) with both rows and for finite support in $k$
for each row used there. Finiteness of the restrictions is a separate
local law. `InvariantFormula` assumes this input from the invariant
expansion for each $\gamma$ and all sufficiently large $S\supseteq V$,
ordered by inclusion. This uses only the eventual consequence of the
admissibility condition on p. 31. The threshold can depend on $\gamma$.
Finally `block` uses $c_M(\mu,S)$ to weight the projected induced
**distributions** and adds the full-group vectors, for comparison with
the invariant distribution on a single stable semisimple part.
