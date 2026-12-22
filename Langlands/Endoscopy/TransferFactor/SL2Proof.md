# Computing the transfer factor for the elliptic torus of SL₂

`sl2Transfer` proves [SL2TransferStatement](SL2.md). The local norm
quotient, the compatible data and embeddings, the cocycle law and the
base change identity are inputs as specified there. The proof uses the
ordinary χ-embedding convention of Langlands–Shelstad (1987), §§2.5–2.6
and 3.5, in the example of §1.1.

## Roots and splitting

The first diagonal entry of `splittingTerm` is $a_2 t(2\omega)$ in the
splitting field. Substituting $a_2=2\omega s$ gives the image of $4dst$,
so descent returns $4dst$. Symmetry identifies the two roots in the
orbit quotient. Applying `deltaII_eq_prod_of_representatives` with
representative $2$ gives the [quadratic root ratio](../EllipticSL2/Classical.md),
which is nonzero by regularity. For the discriminant, $z\bar z=1$ gives

$$
(z^2-1)(\bar z^2-1)=-(z-\bar z)^2=-4db^2.
$$

For a matching pair, $\operatorname{tr}\delta=2a$ and $a^2-db^2=1$ give
$(\operatorname{tr}\delta)^2-4=4db^2$ (`trace_sq_sub_four`), so the
product equals $-((\operatorname{tr}\delta)^2-4)$.
The absolute value removes the minus sign, and the empty root product
for $H$ gives denominator one.

## Comparison of the two χ-embeddings

Take a lift $w=w_u$ in the kernel of $q$. On the endoscopic side the
empty root set forces the empty word and a trivial cochain. The Weyl
section equals one on the kernel. On the group side a reduced word has
length at most one because two successive simple reflections would be
equal and cancel. A single reflection negates the coroot and hence
negates the generator of $\mathbb Z$. Its Tits lift would both centralize
the dual torus and invert its coordinate: by injectivity of `j`, the
dual point with coordinate $2$ would satisfy $2^{-1}=2$. Thus
only the cochain contributes on the group side.

The gauge correction is one at $q(w)=1$. For any allowed choices,
$\Lambda$ has a single root $\alpha$ and $W_{\pm\alpha}=W$, so its
transversal consists of one element $t'$. Right coset uniqueness gives
$t' w (t')^{-1}$ for the first coset cocycle. This element is still in
the kernel, so the second cocycle conjugates it by $v_0$. Equivariance
of the Weil χ-data removes both conjugations, giving the value at $w$
of the character indexed by $\beta=q(t')^{-1}\alpha$. The tensor
contribution at $1$ is

$$
\chi_\beta(w)^{\langle\beta,1\rangle}=\chi(u)^2,
$$

since changing the sign of the root inverts the character and negates
the exponent. Now $c_H(w)=j(c(w))c_G(w)$ and injectivity give
$\chi(u)^2 c(w)(1)=1$. The cocycle law and base change turn this into
$\chi(u)^2\langle c,u/\bar u\rangle=1$. By `IsChi.comparison_iff` the
paired character is the inverse restriction of χ. The witness at the
identity also gives a witness at every point by evaluating the same
pairing there. The argument applies to every witness, hence to the one
chosen by `deltaIIITwo`.

## Product and change of convention

Substitution gives `pinnedClassical` times `rootFactor`, including the
zero extension. `pinnedClassical_eq` cancels the a-data and χ-data and
`whittakerClassical_mul_rootFactor` evaluates the normalization by
$L^{-1}$. For a matching pair, `exists_ll_weight` uses `conjugacy` to
supply a single conjugator. `llFactor_weighted` then compares every
regular reference in [Labesse–Langlands (1979), §2, (2.5.1)](../EllipticSL2/LabesseLanglands.md),
retaining the sign of the change of basis.
