# Negated reversal preserves Arthur’s relative weights and hatted cones

`Langlands.Endoscopy.Truncation.pinnedCone` proves `PinnedConeStatement` from
[`PinnedReversal`](PinnedReversal.md). Fix any field $F$, any $n\in\mathbb N$
and any relative root reflection data $D$ for the diagonal torus of
$\mathrm{GL}_n$. Let $\Delta_0$ be the simple relative roots selected by
`upperCocharacter F n`. Write $\theta$ for `reverseCharacter` and $\sigma$
for `reverseParameter`. Both act by the negative of the longest permutation.
The formulas hold on the full real cocharacter space $\mathfrak a_0$.

## Coroots

Suppose $\alpha$ and $\beta$ are relative roots with $\beta=\theta\alpha$.
`reverseParameter_realCoroot` proves $\sigma(\alpha^\vee)=\beta^\vee$.
Choose a Weyl-invariant inner product $B$ on the real character space using
`ArthurRelative.exists_isWeylInvariantInnerProduct`. Identify each integral
character $\chi$ with $1\otimes\chi$ in this space. The normalizer element
for `Fin.revPerm` acts by the reversal permutation on characters by
`weylAction_permNormalizer`. Negating both arguments of $B$ cancels the two
signs, so $B(\theta\chi,\theta\psi)=B(\chi,\psi)$.

By `parameter_ext` it suffices to compare evaluations on integral characters.
Every such character has the form $\theta\chi$. Using `eval_reverseParameter`
and `RelativeRootReflectionData.coroot_formula` gives

$$
\begin{aligned}
 (\theta\chi)(\sigma(\alpha^\vee))
 &= \chi(\alpha^\vee)
  = \frac{2B(\chi,\alpha)}{B(\alpha,\alpha)} \\
 &= \frac{2B(\theta\chi,\beta)}{B(\beta,\beta)}
  = (\theta\chi)(\beta^\vee).
\end{aligned}
$$

This uses the coroot formula for the given $D$ throughout.

## Weights

For $\alpha\in J\subseteq\Delta_0$, `weight_reverseParameter_of_subset` proves

$$
 \varpi^{\theta J}_{\theta\alpha}(\sigma H)=\varpi^J_\alpha(H).
$$

`reverseCharacter_simpleRelativeRoots` gives $\theta J\subseteq\Delta_0$.
By `upperCocharacter_generic` and `isCompl_corootSubspace_aSpace`, the
coroots of $J$ together with the common kernel of $J$ span $\mathfrak a_0$.
The proof uses `LinearMap.ext_on` to compare the two linear forms on this
spanning set.

* For $\beta\in J$, the coroot calculation and `weight_coroot` give
  $\delta_{\theta\alpha,\theta\beta}=\delta_{\alpha,\beta}$ by injectivity
  of $\theta$.
* If $H$ lies in the common kernel, then $(\theta\beta)(\sigma H)=\beta(H)=0$
  for every $\beta\in J$. Thus $\sigma H$ lies in the common kernel of
  $\theta J$. Both weights vanish by `weight_eq_zero_of_mem_rootAnnihilator`.

## Hatted cones

For $I\subseteq J$, `tauHat_eq` tests strict positivity of the weights
indexed by $J\setminus I$. Injectivity gives
$\theta J\setminus\theta I=\theta(J\setminus I)$. Reindexing the tests and
applying the weight identity at $H-T$ gives

$$
 \widehat\tau_{\theta I}^{\theta J}(\sigma H-\sigma T)
 =\widehat\tau_I^J(H-T),
$$

since $\sigma$ is linear. This includes $I=J$, when the empty family of
inequalities gives the value $1$. The height $H$ and truncation parameter
$T$ are arbitrary vectors here. Comparing adelic height maps is a separate
question.

## Conventions

These identities follow from the linear algebra of
[`ArthurRelativeCombinatorics`](../../GroupScheme/Rational/ArthurRelativeCombinatorics.md)
and the pinned action. Arthur, *A trace formula for reductive groups I*
(1978), §1, pp. 915–916, gives the parabolic spaces and dual bases, and §5,
p. 936, defines the strict cone tests. The diagonal action comes from the
signed antidiagonal conjugation of inverse transpose in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, v3, §1.4, p. 18, with trivial coefficient
action. The source identifiers and hashes are given in
[`PinnedReversal`](PinnedReversal.md#sources).
