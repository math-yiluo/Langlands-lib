# Galois correction and Frobenius at the origin

Put $H=C.\mathrm{point}(h)$. The shift in `Chart.OriginModel.conjugate`
sends $g$ to $HgH^{-1}$. Transporting the Galois action through this shift gives
$$
 s\longmapsto b\sigma(s)b^{-1},\qquad b=H\sigma(H)^{-1}.
$$
This identity motivates `Chart.originCorrection`, which returns $b$ for any
$h$ and $\sigma$. In `Chart.OriginModel.exists_fixer_section_corrected` the
definition of `fixerReduction` supplies the integral section for a rational
fixer element. Its geometric point is fixed by the displayed action since
$\sigma(g)=g$.

## The coordinate calculation

Assume `C.Realizes t`, `t.Position v`, `C.Shift v h` and that $\sigma$
realizes `frobeniusOperator k`. Write $\tau$ for this operator and $q$ for
the cardinality of $k$. `OriginCoords.reduces_frobenius` proves that a vector
$X$ with integral coordinates of residue $z$ gives a vector
$\operatorname{Ad}(b)\sigma(X)$ with integral coordinates of residue
`t.frobenius τ z`.

First, `TameFrame.realizes_iff` computes the Galois action on residues of all
integers of the separable closure. The inertia coordinate of $\tau$ is trivial,
so every chosen tame root of the uniformizer has Galois ratio of residue one.
This ratio is a root of unity of order prime to the residue characteristic.
`TameFrame.eq_of_residue_eq` gives equality with one. Thus $\sigma$ fixes the
chosen powers $\pi^d$ at tame rational depths, including negative depths.

The corrected action on vectors equals shifting back by $H^{-1}$, acting by
$\sigma$, then shifting by $H$. The shifts leave toral coordinates unchanged.
On a root $a$, let $d$ and $e$ be the values of $v$ at $a$ and its image
under `t.index τ`, and put $s=t.\mathrm{shift}(\tau,a)$. The position condition
gives $e+s=d$. By `Chart.adjoint_point_expand` and `Chart.smul_expand`,
the coefficient $x$ is carried to
$$
 \pi^e\sigma(x/\pi^d)c=(c/\pi^s)\sigma(x),
$$
where $c$ is the multiplier supplied by `Chart.Realizes`. Both $d$ and $e$
are tame, so $s$ is tame too. By `TameGrading.reduce_eq`, the normalized
multiplier is integral with residue `t.residue τ a`. The resulting residue
is this factor times $\bar x^q$, as required.

## Comparing adjoint maps

`Chart.OriginModel.adjoint_reduce_conj_frobenius` takes two integral sections
$x,y$ whose geometric points are related by the corrected action. It proves
$$
 \operatorname{Ad}(\mathrm{reduce}(y)) =
 \operatorname{Ad}\bigl(\Gamma.\mathrm{twistPoints}(\mathrm{Frob}_q(\mathrm{reduce}(x)))\bigr).
$$
To test this equality, lift arbitrary residue coordinates to integral ones.
The character lattice is projective over $\mathbb Z$, so its toral coordinates
lift through the surjective residue map. Root coordinates lift individually.
The zero-depth split bound is equivalent to integrality of all coordinates.
By `OriginModel.mem_integralPoints` the adjoint action of $x$ preserves this
bound, so the transformed vector also has residue coordinates.

Apply `OriginModel.adjoint` to $x$ on the lift and to $y$ on its corrected
Galois transform. Naturality of the adjoint action identifies the second
output with the corrected transform of the first. On the special fibre,
`GeometricGrading.frobeniusLie` gives the same transformation on coordinates.
Here `OriginCoords.autLie_adjoint` uses base change and
`SplitExistence.targetMapLinear_adjoint` for the automorphism in the twist.
The comparison tests all vectors since the coordinate Frobenius is surjective,
by inverting the permutation, unit factors, and residue automorphism.

`Chart.OriginModel.adjoint_fixer_frobenius` specializes the equality to the
single section of a rational fixer. This conclusion concerns the adjoint
representation. Equality of the two group points requires controlling its kernel.
