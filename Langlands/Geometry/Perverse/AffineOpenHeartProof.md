# Affine open immersions on the heart via Verdier duality

The theorem `affineOpenHeart` proves
[AffineOpenHeartStatement](AffineOpenHeart.md) by applying
`affineOpenHeart_of_upper` to [affineUpper](AffineUpperProof.md).
The [upper perverse bound for affine direct image](AffineUpper.md)
is used both on the original object and on its Verdier dual.
This specializes Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
Astérisque 100 (1982), Corollaires 4.1.2 and 4.1.3, p. 103, to affine
open immersions between separated schemes of finite type over a finite
field, with $\ell$ invertible in the field.

## A lower bound by duality

Let $j:U\to X$ be affine of finite type and let $K$ have perverse degrees
at least $n$. In `ge_affineShriek`, [middleDuality](MiddleDualityProof.md)
gives the upper bound $-n$ on $D_U K$. The affine direct image hypothesis
at this cut gives the same upper bound on $Rj_* D_U K$. To transport it,
use the isomorphisms
$$
 Rj_*D_UK \simeq Rj_* R\mathcal{H}om(K,Rj^!\omega_X)
            \simeq D_X Rj_! K.
$$
The first uses the inverse of `upperShriekDualizingComplexIso` inside
internal Hom. The second is Verdier exchange at $\omega_X$, invertible
by `isIso_verdierExchange`. Applying `middleDuality` on $X$ gives the
lower bound $n$ on $Rj_!K$.

## The four bounds at degree zero

Now let $j$ also be open, and take $K$ in the middle heart on $U$.
The affine hypothesis gives the upper bound on $Rj_*K$ and
[ge_push](SeparatedDirectImageProof.md) gives its lower bound by
adjunction. For extension by zero,
[le_extendByZero](OpenRestrictionProof.md) gives the upper bound. The
isomorphism `boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek`
transports the lower bound just proved from $Rj_!K$ to `extendByZero`
applied to $K$. All four bounds have cut zero, so the two derived
objects themselves belong to the heart for the given bounded
constructibility witnesses.
