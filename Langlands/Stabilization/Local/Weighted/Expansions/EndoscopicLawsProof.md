# Proof of the evaluation and lattice identities

`endoscopicLaws` proves `EndoscopicLawsStatement` with its universe
parameters `u v w x y z` left free. The source is Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (Birkhäuser,
2016), II.3.8, printed pp. 292–294, and the proof of the proposition of
II.3.9, printed pp. 295–296.

The normalization is that of the statement. Haar measures are fixed
compatibly. The weights `matrixEndoscopicFactor L.datum (R.E i).datum` are
the factors $i_{\mathbf M'}(\tilde G,\widetilde G'(\tilde s))$, the ratios
of center indices of II.1.12, and are zero for nonelliptic data. Germs on
the two split tori use the residue-normalized absolute value of $F$ and
the same positive denominator $N$ for the root numerators. The proof uses
only the definitions, so it holds for any such fixed choices.

## The identity case

In the quasi-split inner case with $\mathbf M'=M$, II.3.8 (p. 294)
replaces the term for $\tilde s=1$ by $\sigma^{\tilde G}_J(\delta,a)$. By
the definition II.3.5 (1) of $\sigma^{\tilde G}_J$ the sum is then
$\rho^{\tilde G}_J(\delta,a)$. `rhoIdentityJ_eq` proves this in Lean.
Write $c_i$ for
`endoscopicFactor (D.E i).datum.IsElliptic 1 (matrixCenterIndex (D.E i).datum)`.
Then `rhoIdentityJ D J` is `D.sigma J` plus the sum of
$c_i\cdot$`D.projected i J` over all parameters $i$.

The proof splits this sum along the predicate `contributes D.E D.S' D.n J`
with `Fintype.sum_subtype_add_sum_subtype`. Off the predicate
`StableRow.projected` is zero by definition. Unfolding `StableRow.sigma`
and `sigmaJ` gives the term `rationalRhoJ ... ∘ forgetStable` plus a sum
over the same subtype. Each summand of that sum is the linear map of
`projected` with coefficient $-c_i$. The two sums over the subtype are
combined with `Finset.sum_add_distrib`. Each summand becomes
$(-c_i+c_i)\cdot\varphi_i=0$. What remains is `StableRow.rho J` by
definition.

## One class over a lattice

II.3.8 (p. 294) observes that the sum over $J'\mapsto J$ is empty or has
one element. `above_card` proves `(R.above i J).card ≤ 1` with
`Finset.card_le_one`. Two members of `R.above i J` have the same image
`J'.map (integralPull X.M) = J`. The map `integralPull X.M` is injective
by `X.inj`, so `Submodule.map_injective_of_injective` makes the two
classes equal.

## Transfer on representatives

On p. 293 the transfer factors through the two induction quotients.
`CoefficientTransfer.quotient` is defined as `Submodule.mapQ` of
`CoefficientTransfer.fibre`. Its value on the class of $\delta$ is the
class of `X.fibre δ` by definition, and the Lean proof is `rfl`.

## Evaluation at one lattice

Let $t$ be `X.quotient R.r (R.E i) (R.r' i) (R.square i)`. The private
lemma `pair_pull` states

`pairGerm w (TensorProduct.map (R.pull i J J') t v) = X.e (pairGerm (w.comp t) v)`

for every tensor $v$ in the germ space of $J'$ tensored with the stable
quotient. The proof is by induction on tensors. Both sides are additive,
and on $g\otimes q$ both are $w(t\,q)\cdot X.e(g)$ because `X.e` is
linear.

`pair_sum` gives the formula for one lattice $J$. It unfolds
`rhoEndoscopicJ` and distributes `pairGerm w` over the sums and scalar
multiples. `Finset.sum_attach` replaces the sum over the subtype
`R.above i J` by the sum over the finite set. For $J'$ in `R.above i J`
the class $J'$ lies in `classes (R.S' i) R.n`, so `stableValue` takes the
branch `pairGerm w' (R.smaller i J' h δ)`. Then `value i J' δ w` is the
right side of `pair_pull` applied to `R.smaller i J' _ δ`, and the left
side is the corresponding term of `rhoEndoscopicJ`.

## Regrouping by the image lattice

In the proof of the proposition of II.3.9 (p. 295) the sum over $J'$ is
decomposed into a sum over $J$ and a sum over the $J'$ with $J'\mapsto J$.
`pair_classes` carries out this step. It sums `pair_sum` over
`classes R.S R.n` and exchanges the sums over $J$ and $i$ with
`Finset.sum_comm`. It then moves the weight outside with
`Finset.smul_sum`. For each $i$, `R.classMap i` shows that
$J'\mapsto$ `J'.map (integralPull X.M)` sends `classes (R.S' i) R.n` into
`classes R.S R.n`. `Finset.sum_fiberwise_of_maps_to` then turns the double
sum over $J$ and `R.above i J` into the sum over all of
`classes (R.S' i) R.n`. Each endoscopic class is counted once, at its
image. The regrouping of Levi spaces and the product formula for the
weights in II.3.9 are not used.

`endoscopicLaws` combines `rhoIdentityJ_eq`, `above_card`, the
definitional transfer formula, `pair_sum` and `pair_classes`.
