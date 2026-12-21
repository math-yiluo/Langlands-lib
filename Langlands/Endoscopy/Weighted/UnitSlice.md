# Equisingular unit slices from point integrals

`UnitSliceStatement` is a sufficient condition for the equisingular slice
in `UnitExtension` and for the local formula `LeviSlices.AtClass`. Its
motivation is the passage to equisingular classes in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.4.5,
pp. 304–305, with the normalization of II.1.2, pp. 185–186. It combines
`ParabolicIncidence`, `UnitIntegrability`, `OrbitValues` and
`OrbitalSlices`. The assertion is conditional and this module gives no proof.

## Integral hypotheses

Use `LeviSlices` for the Levi $M$ in $G$, its twisted inclusion $i$, the
character $\omega$, the weight $v$ and the unit $f$ on the ambient twisted
space. Keep its Haar measures, each giving the specified compact open
volume one. At every point $x$ of class $y$ where the stabilizer character
is trivial, `PointIntegrals` requires a subgroup $Z$ of $M$ centralizing
$i(x)$ on which $\omega$ is trivial. The same Haar measure on $Z$ gives
both quotient measures through `OrbitMeasures`.

For two finite dimensional automorphisms $\alpha,\beta$ over the local
field $F$, write $d$ for `twistedDiscriminantFactor`. Require
$\det(1-\beta)=\Delta(y)$ and $d(\alpha)\ne0$. There must be a single
distribution $\tau$ on the orbital test quotient satisfying
$$
\tau(O.\mathrm{test}(h))=d(\alpha)\int_{Z\backslash M}
 h(m^{-1}\cdot x)\omega(m)\,d\dot m,
\qquad
R.r(\tau)=d(\alpha\oplus\beta)\int_{Z\backslash G}
 f(g^{-1}i(x)g)\omega(g)v(g)\,d\dot g.
$$
The first formula uses the acting group identified with $M$ and requires
absolute convergence for all Schwartz–Bruhat tests $h$. The second uses
the Lean integral with no separate convergence hypothesis. These value
formulas and the linear models for the discriminants remain inputs.

## Local conclusion

Assume the usual Hausdorff and local compactness hypotheses of the
statement, a totally disconnected class space, a topological ambient
twisted space, continuity from $M$ to the acting group and a unitary Levi
character. Suppose there is a closed contracting chart for $i$ and $N$,
with isolated radical stabilizers over $c$ and $G=MNK$ for the unit level
$K$. Suppose $\Delta$ is continuous at $c$ and nonzero there. Near $c$
assume the two formulas above and the relative factor
$D.\mathrm{ratio}(y)=|\Delta(y)|_F^{1/2}$ in the residue normalization.

The conclusion gives `UnitData` and `AtClass` at $c$. In particular, on
nearby classes the ambient integrand is strongly measurable and absolutely
integrable for the point formulas. Proper incidence gives compact support
modulo $M$ at each such class. The inner integral at $g$ uses precisely
the restricted test `D.test g`. The single distribution in the hypothesis
forces vanishing on the test kernel and is unique because `O.test` is
surjective. This connects the formulas to generation on the full local
fiber. The result does not furnish the parabolic or the point formulas.
