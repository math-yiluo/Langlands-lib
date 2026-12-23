# Tate's projection in ratio coordinates

Kaletha, *Global rigid inner forms* (2018), §3.1, recalls Tate's maps
between the augmentation sequence and the idèle sequence. Extending the
top row from $S$-idèles to all idèles gives

$$
1\longrightarrow E^\times \longrightarrow J(E)\longrightarrow C(E)\longrightarrow 1.
$$

`Index.TateValue` describes a map from the free abelian group on $S_E$
to $J(E)$ whose composite with the projection to $C(E)$ factors through
augmentation. It stores the value $x_a$ at each place $a$ over $S$.
The condition on these values is that their idèle classes coincide.
The module only uses this middle component, so it also applies when
$S_E$ is empty. It imposes no arithmetic normalization on the classes.

`TateValue.ratio` is the unique element $z_{a,b}$ of $E^\times$ with
principal idèle $x_a/x_b$. Existence follows by equality in the idèle
class quotient. Injectivity of the diagonal field embedding gives
uniqueness and reduces the product and cancellation formulas to those
for idèles. These are precisely the values on $[a]-[b]$. After embedding
$E$ in $\bar F$, the formula $z_{a,c}/z_{b,c}=z_{a,b}$ shows that they
lie in `PlaceRatios`. If there are no places the function is unique.
This gives the homomorphism `TateValue.toRatios`.

The finite quotient acts by $x_a\mapsto q(x_{q^{-1}a})$ in the sense
that $(q x)_a=q(x_{q^{-1}a})$. Its action on idèles uses
`relativeIdeleAut` and the fixed-field equivalence `quotientEquivGal`.
Equivariance of the diagonal embedding gives `ratio_smul`, and the
formula for restriction of an absolute automorphism to $E$ proves
`toRatios_smul` after inflation.
