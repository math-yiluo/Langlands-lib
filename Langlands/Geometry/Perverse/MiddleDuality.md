# Verdier duality and the middle bounds

`Langlands.Geometry.Perverse.MiddleDualityStatement` concerns a separated
finite type scheme $X$ over a perfect field of positive characteristic
prime to $\ell$. It uses the bounded constructible category `Db` and the
bounds from [Basic](Basic.md). Write $\omega_X$ for the dualizing complex
relative to the field and $D_X K$ for the corresponding Verdier dual.

For each integer $n$, `DualizingTest` requires
$$
\operatorname{Hom}(A\otimes^{\mathbf L}K,\omega_X)=0
\qquad\text{for all } A\in{}^pD^{\le -n-1}.
$$
The statement identifies this test with $K\in{}^pD^{\le n}$ and gives
both duality equivalences
$$
 K\in{}^pD^{\le n}\iff D_XK\in{}^pD^{\ge -n},\qquad
 K\in{}^pD^{\ge n}\iff D_XK\in{}^pD^{\le -n}.
$$
The index $-n-1$ in the test comes from the definition of `ge` by right
orthogonality, together with tensor and internal Hom adjunction.

## Source and formulation

Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), §2.2.8, give the exchange of dual perversities. Sections 2.2.9–12
carry this over to finite type schemes. See also §§2.2.14 and 2.2.18–19
for the adic setting, §1.3.4 for orthogonality and (4.0.1) for the middle
sign. On strata of dimension $d$ the value $-d$ is self-complementary
since $-2d-(-d)=-d$. This formulation uses the pro-étale condensed
$\overline{\mathbb Q}_\ell$ realization, with `verdierDual` from
`WeilConjectures.PoincareDuality.Verdier`. The statement concerns bounds
on objects. It makes no comparison of models of adic coefficients.
