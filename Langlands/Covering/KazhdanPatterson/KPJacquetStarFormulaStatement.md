# Normalized Jacquet characters on block stars

`KPJacquetStarFormulaStatement` states a character identity for normalized
Jacquet modules. It includes no assertion about irreducibility or vanishing
of the covered module. The identity is stated here without proof.

## Normalizations

Use a characteristic-zero nonarchimedean local field containing a primitive
`n`-th root of unity with `n > 0`. In every rank use the Steinberg family
with central kernel, coefficient map taking each defect to the inverse of
`H` (the Hilbert pairing or its inverse), initial parameter zero, and
determinant twist of parameter `c`. Fix local splittings and a common faithful
coefficient character `ε`.

`kpLinearCharacter` is the local distribution character value of a smooth
linear representation when admissibility and such a value hold. It is zero
elsewhere. For one block put
\[
 R_\tau(x)=\Delta(x^n)^{-1}\sum_{t^n=x^n}
 \Delta(t)\Theta_\tau(t)\epsilon(x^*/t^*).
\]
This is `kpLinearRootTrace`, with the corrected star of `KPCharacterLift`.
When the power is regular semisimple, its roots lie in its centralizer torus,
so the fibre is finite and each root is regular semisimple. Lean uses `finsum`.

Suppose `IsKPCharacterLift` holds for a genuine smooth representation `L`
and a smooth linear representation `π` in rank `r`. This includes admissibility
and irreducibility. No square-integrability or scalar character is required.
For any nonempty block shape take the two normalized Jacquet modules `Jt`, `J`
for the standard upper parabolic, using `kpNormalizedJacquet` and the linear
functor for `LocalFieldData.ofInstances F`. At any tuple `x` whose block
powers are regular semisimple the assertion asks for `HasKPLeviStarValue`
of `Jt` at the product of corrected block stars, with the following values.

* For zero `J` the value is zero.
* If `J` is equivalent to an external tensor of irreducibles `τ i`, the
  value is \(C_r^{-1}\prod_i R_{\tau_i}(x_i)\), where
  \(C_r=d_F(d_r)|n|_F^{r/2}\) is `kpCharacterLiftConstant F r n c`.

## Derivation and extra scope

J. Zou, *Local metaplectic correspondence and applications*, §3.1, (3.2)
on p. 9 and Lemma 3.5 on p. 11, and §3.3, proof of Proposition 3.10 (2),
pp. 14–16, especially (3.4), (3.7) and (3.8)
(`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
Zou uses separated blocks with elliptic powers in (3.4). The identity here
requires a further argument for general regular block powers.

The intended derivation translates each block by successive powers of a
fixed scalar, choosing the scalars to be `n`-th powers with strictly increasing
absolute values in block order. For large translation exponents all ratios
from an earlier to a later block contract, as required for the upper radical.
This choice specifies the direction of contraction independently of the
ordering in (3.3). The Casselman trace comparison would then identify the
ambient and Levi characters after weighting by their Weyl factors as in (3.4).
The inverse half modulus in normalized coinvariants accounts for the ratio
of these factors. With disjoint spectra every root is block diagonal. Using
(3.2), the block star formula and the tensor character formula gives the
displayed product, or zero in the first case.

To remove the translation, one can seek an invertible linear recurrence
for both sides. On the cover the shifts of the block stars are powers of a
central Levi element. A central operator on a finite-length module with
scalar action on the simple factors satisfies a polynomial with nonzero
constant term. On the linear side the fibre translates by the same block
scalars as the argument, preserving the discriminants and star ratios.
The scalar actions on the irreducible factors therefore give a geometric
sequence. A common recurrence propagates the comparison back to exponent
zero. This route uses the character comparison before any argument about
square-integrable constituents.
