# Orbital integrals and the local comparison

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
Lemma 5.1, pp. 62–71. The ordinary comparison uses (5.1)–(5.2) and the
endoscopic comparison uses (5.4)–(5.5). The same argument applies on a
fixed central slice in either basis.

## The two expansions

Take $E=\mathcal H(\Omega_v,X_v)$, with $X_v$ fixed as on pp. 63–64.
Write $\varphi f$ for the transform of the test $f$ on the complexified
parameter space $X$ before quotienting by the finite stabilizer $W$.
The map $e:T\to X$ parametrizes the tempered points. Use Haar measure
$\mu$ on the torus $T$, incorporating any normalization in the densities.
`FourierDensity μ e φ J ρ` asserts both integrability and the formula
$$
 J(f)=\int_T \rho(t)\,\varphi f(e(t))\,d\mu(t).
$$

Fix the factors away from $v$. Suppose the resulting form $L$ is a finite
sum of evaluations of the transform, and the restricted identity gives
$L=0$ on the common kernel of a finite family $J_i$ of orbital integrals.
`fourierDensity_of_ker` uses `mem_span_of_iInf_ker_le_ker` to write
$L=\sum_i b_iJ_i$. This works for a dependent family as well. Substitution
of the individual densities $\rho_i$ followed by integrating a finite sum
gives the density $\sum_i b_i\rho_i$. This supplies the integral side of
(5.2) or (5.5) without choosing the biorthogonal tests of p. 64.

`vanishes_on_slice` applies `Torus.sum_eq_zero_of_integral` to the range of
$\varphi$. Its hypotheses include a frequency with nonconstant affine
character translates on $T$, an algebra containing the translates and
their reciprocals, and closure of the image under multiplication by the
invariant elements of that algebra. The finite evaluation sum then vanishes
for every test. Only integrability against each test is used for the densities.

## From a slice to a place

`remove_on_component` takes $A=\mathcal H(\Omega_v)$ as the supremum of
its central slices and $D=\mathcal H_v^{00}$. It is enough that the common
kernel on each slice maps into $D$. Thus vanishing on $A\cap D$ implies the
kernel hypothesis on every slice. The slice comparisons yield vanishing on
$A$ by linearity. `removeAt_of_comparison` applies this to the partial linear
form obtained by fixing all the other factors and gives `RemoveAt` from
`Langlands.Stabilization.Ordinary.Spectral.Elimination`. Its `hcomp` argument
is the slice implication proved by `vanishes_on_slice` when the two expansions
and multiplier data are available.

The results are conditional on these local and spectral data. In particular,
they do not construct the finite family detecting the orbital conditions,
the discrete expansion, the Fourier transforms of orbital integrals, or the
Paley–Wiener description of the image. In the endoscopic case the orbital
formula must be supplied for the chosen endoscopic transform.
