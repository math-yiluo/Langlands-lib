# Comparison for a Weyl lift from a minimal refinement

This module connects the archimedean calculation for a single split root to an ambient regular comparison in the reduction of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. All comparisons use smooth normalized induction and the indicated Jacquet integral measures.

`WeylLift.MeromorphicFamily.JacquetComparison` at $ν$ with scalar $r$ requires two entire Jacquet families $Ω,Ω'$ for the specified cells, character and inducing form, both nonzero at every parameter. It requires regularity of the family $N$ at $ν$ and the equation

$$
r\,Ω'_{wν}(N(ν)f)=Ω_ν(f).
$$

`JacquetComparison.at_families` gives the regular comparison for any two entire families with these same integral normalizations by `EntireJacquet.unique`.

## Transfer to the ambient group

Let $P$ be the outer pair, $Q,S$ minimal pairs in the zero Levi of $P$, and $w$ an inner lift from $Q$ to $S$. Use `MinimalCells` for both refinements, with the same outer cell and the same inner Whittaker subgroup and character. The two full measures are the respective pushforwards of the inner and outer product measures.

Assume `CuspidalJacquetExistence`, an irreducible unitary inducing representation $σ$, a nonzero continuous linear form $ℓ$, imaginary inner and outer parameters $x,y$, and the quotient measure law for $w$ with a measure finite on compacts. Specify the inner operator family by `ByIntegral` and the ambient one by `ByIntegral` with `ambientMeasure` and `refinementMultiplier`. Suppose the inner regular comparison at $x$ holds with scalar $r$ for any two entire Jacquet families on the inner cells.

`WeylLift.jacquetComparison_of_minimal` proves `JacquetComparison` at the combined parameter with the same scalar. `MinimalCells.families` produces the inner and full families and Jacquet heredity on both sides, since transport by $w$ preserves unitarity and irreducibility. The outer cell has s-finite measure by its opposite radical description. Apply `comparison_of_refinement` to the inner comparison and the two instances of heredity.

## Split specializations

`SplitRadical.real_minimal_comparison` and `complex_minimal_comparison` take $Q=S$ and use the same triple of cells on both sides. The inner cell and character come from the split coordinate with the scaled additive Haar measure and additive character. The lift represents the image of the standard Weyl matrix. The compact weight of $ℓ$ is specified by `SplitCompact` for character data of exponent zero. For additive scale $a$ and positive measure scale $c$, require $c^2=|a|$ over the reals or $c=\lVert a\rVert$ over the complex numbers.

For the associated single-character grade $B$, put $H=\mathrm{wallVector}(1)$ over the reals and $H=\mathrm{wallVector}(2)$ over the complex numbers. The inner multiplier at $t$ is the reciprocal of `B.inverseArthur` at $t(H)$. The two theorems derive the inner comparison using `real_comparison` or `complex_comparison` and transport it with scalar `B.ratioAt` at $x(H)$. These results retain the two integral presentations, the compatible cells, and the cuspidal existence hypothesis.
