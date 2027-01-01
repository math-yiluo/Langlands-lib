# Naturality of the genuine torus correspondence

`ReductionCorrespondenceStatement` is the correspondence assertion of
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), Construction 5.1.5, pp. 1259–1260,
Proposition 5.4.6, pp. 1267–1273, and Proposition 5.5.1, p. 1274, for
(5.5.1). The correspondence is that of Theorem 3.4.3
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

`CoverDatum.HasReductionLLC` collects conclusions for **one** signed set.
It asks for the local double cover properties, continuous χ-data, gauges
and Tits systems, and the unique normalized family of genuine
correspondences in every Tits system. It contains no assertion about
transport between different signed sets.

The first part supplies these conclusions for a torus split by $K$, using
ordinary torus LLC, its induction normalization, and the Artin family.
In characteristic zero this uses the local theorems of `DoubleCover`,
`TitsSystem` and `GenuineCorrespondence`. The alternative input
`SignedLocalInputsStatement` in `Levi.LocalInputs` supplies the local
results in arbitrary characteristic. The first part can be applied to
each of the two tori in its own index universe.

The second part uses the two sets of local conclusions. It assumes the
forward signed surjection $π:R\to A$ over $f:S\to T$, stabilizer norm
compatibility of the common reciprocity function, and ordinary torus LLC
natural for $f$. The Weil projection $q$ is surjective onto the finite
Galois group. For each pair of Tits systems there are the unique maps with
the formulas of `IsReductionLift`, `IsReductionDual` and `IsReductionWeil`.
Write these maps as $g$, $h_p$ and $k_p$ respectively. For a genuine
character $θ$ of the target cover the statement asserts

$$\Phi_{p\circ π}(θ\circ g)=[h_p\circ φ]
\qquad\text{whenever}\qquad \Psi_p(θ)=[φ].$$

Here $\Phi$ and $\Psi$ satisfy `TitsSystem.IsCorrespondence` for the
source and target. The equality holds for **every** representative $φ$.
The parameter on the right is given as an actual `ParameterLift`. Its
section in the Weil pullback is pointwise the image under $k_p$ of the
section of $φ$. In particular the induced class is independent of the
chosen representative.

The χ-data normalization reduces the square to the character comparison
in `ReductionLift` and the single coboundary of `ReductionParameter`.
The quotient of two genuine characters of one cover descends to an
ordinary torus character. Surjectivity of ordinary LLC and compatibility
with twisting then extend the comparison to every genuine character.
This is the forward case of the combination on p. 1274. The other
direction of signed surjection in (5.5.2) is outside this statement.
