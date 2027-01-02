# Support of the normalized orbit integral in the valuation image

`orbitHeightSupport` proves `OrbitHeightSupport` for any `SourceSpace`
over a nonarchimedean local field, in either characteristic. Write $p$
for the projection of the rational points to their discrete valuation
image, written multiplicatively. For a compact locally constant test
$h$, the normalized character integral $C_h$ on each ordinary orbit satisfies

$$p(\operatorname{supp}C_h)\subseteq p(\operatorname{supp}h),$$

where support means the set of nonzero values. Consequently the pairing

$$
\int_G \overline{f(y)}\,\omega(g)\, C_h(g^{-1}y\alpha(g))\,dy
$$

vanishes unless $p(g^{-1}\alpha(g))$ belongs to the finite set
$p(\operatorname{supp}h)\,p(\operatorname{supp}f)^{-1}$. This set works
for every `RationalSourceFourierData` and every semistandard index and
orbit in those data. There is no extra hypothesis on $\omega$.

The order of the tests comes from J.-L. Waldspurger, *La formule des
traces locale tordue*, arXiv:1205.1100v2, §§3.1–3.2, pp. 48–49
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
Section 3.2 expands the second test and uses Schwartz decay along the
moving center. The finite support conclusion here is an internal
refinement for compact tests. It gives no bound in the other Cartan
directions and makes no assertion of outer integrability.

## Commuting the synthesis with twists

For a Schwartz function $h$, take its Fourier section on the given orbit
and apply `componentPacket` to get a linear operator $S$. Smoothness of
the section follows from `fourierFamily_mem_componentSpace_of_compact_eq`.
The character inversion identity `componentPacket_eq_characterOrbitIntegral`
identifies $S$ with the selected integral. On the Schwartz image of a
compact test this is exactly `orbitCharacter` from `OrbitChambers`.
It uses `OrbitSelection.choose`, the component density and formal degree,
and the normalized `componentOrbitMeasure`. The external coefficient
`sourceWeight` is omitted.

For a unitary unramified character $\chi$, `synthesis_twist` proves

$$S(h\chi)(y)=\chi(y)Sh(y).$$

Translate the orbit by the restriction of $\chi$ to the inducing Levi.
`measurePreserving_orbitHomeomorph` applies because the translation acts
on the unitary character group by a Haar-preserving translation. At
the new point use the twist of the old inducing object. This is justified
by `formalDegreeCharacter_eq_of_point_eq` since the two choices represent
the same class. Inversion invariance of the ambient measure used here
follows from its left and right invariance. The density and the formal
degree are unchanged by `componentDensity_twistPointEquiv` and
`componentFormalDegree_twistRepresentative`. The remaining induced
character identity is `semistandardInducedCharacterTwist`. These steps
work for arbitrary semistandard indices, including the full Levi.

## Eliminating a valuation

Two different elements of the discrete image are separated by some
circle character $\psi$. Indeed, after lifting the elements to the group,
equality for all such characters implies equality of all the Laurent
monomials on the unramified torus. `torusCharacter_injective` then gives
equality of the integral coordinate vectors and hence the elements.

Suppose $p(y)$ is outside a finite set $E$ containing the valuations of
the support of $h$. Induct on $E$. For $a\in E$, separate $p(y)$ and
$a$ by $\psi$, and let $\chi=\psi\circ p$. Then $h\chi-\psi(a)h$
has support over $E\setminus\{a\}$. The induction hypothesis and the
twist identity give $(\psi(p(y))-\psi(a))Sh(y)=0$, so $Sh(y)=0$.
The empty set gives the zero input. Compact tests satisfy the finiteness
hypothesis because the topological support is compact and its image
under the continuous map $p$ into a discrete group is finite.

Finally a nonzero integrand requires $f(y)\ne 0$ and a point $x$ with
$h(x)\ne 0$ and $p(x)=p(g^{-1}y\alpha(g))$. Thus $p(g^{-1}\alpha(g))$
belongs to the finite set of products $p(x)p(y)^{-1}$ for points of the
two test supports, independently of the ordinary data. Outside that set
the integral is zero by pointwise vanishing.
