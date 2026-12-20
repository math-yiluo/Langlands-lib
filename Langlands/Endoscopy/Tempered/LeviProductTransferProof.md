# The defining identity on a product of twisted Levi factors: proof

`Langlands.Endoscopy.Tempered.leviProductTransfer` proves
[`LeviProductTransferStatement`](LeviProductTransferStatement.md) in all eleven universe
parameters `b`, `m`, `d`, `a`, `l`, `e`, `k`, `v`, `g`, `j` and `x`, for the type exactly as
stated there. It proves both conjuncts: the orbital equality on product tests and the
weighted character identity. The sources (AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 30, Lemma 6.3.1 on
pp. 106–107 and §D.2 on pp. 181–182) and the meaning of the hypotheses are on the statement
page. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The module makes the statement module's declarations `quotientMeasurable` and
`quotientBorel` (the Borel σ-algebra on a left coset space) local instances again, so that
the quotient measures of `LeviOrbitMeasure` carry the same measurable structure as in the
statement.

## Notation

For a family `L : LeviOrbitFamily Γ μ θ`, a factor `i`, a parameter $\gamma_i$ and a
representative $r$ of `L.R i γᵢ`, write $\delta_{i,r}$ for `L.point i γᵢ r`, $d_i(r)$ for
`L.weight i γᵢ r` and

$$
O_i(r,f_i)=\int_{H_{i,\delta_{i,r},\theta_i}\backslash H_i} f_i(x^{-1}\delta_{i,r}\theta_i(x))\,d\dot x
$$

for `twistedOrbitalIntegral (θ i) δᵢ,ᵣ (L.atPoint i γᵢ r).quotient fᵢ`. Thus
$S_i(\gamma_i,f_i)=\sum_r d_i(r)\,O_i(r,f_i)$ is `L.factorSum i γᵢ fᵢ`, and
$S(\gamma,f)$ is `L.productSum γ f`. Write $\otimes_i f_i$ for `SchwartzBruhat.piTensor f`,
the function $x\mapsto\prod_i f_i(x_i)$, and $\Theta$ for `Character.distribution`.

## Product sums of pure tensors

The auxiliary theorem `LeviOrbitFamily.productSum_piTensor` states, for groups $H_i$
satisfying the topological and measurable hypotheses of the statement, Haar measures
$\mu_i$, continuous endomorphisms $\theta_i$, a family `L`, a tuple of parameters $\gamma$ and
test functions $f_i$:

$$
S(\gamma,\otimes_i f_i)=\prod_i S_i(\gamma_i,f_i).
$$

Proof. By `Fintype.prod_sum` (expansion of a product of finite sums),

$$
\prod_i\sum_r d_i(r)\,O_i(r,f_i)=\sum_{r=(r_i)_i}\ \prod_i d_i(r_i)\,O_i(r_i,f_i),
$$

the sum running over the tuples `r : ∀ i, L.R i (γ i)`, which are also the indices of
`productSum`. Compare the two sums term by term. By `Finset.prod_mul_distrib` the term on the
right is $\prod_i d_i(r_i)\cdot\prod_i O_i(r_i,f_i)$, and the weight
$\prod_i d_i(r_i)$ is the one of `productSum`. It remains to show that the twisted orbital
integral of $\otimes_i f_i$ for the twist `piTwist θ` at the tuple
$(\delta_{i,r_i})_i$, with respect to `(L.atTuple γ r).quotient`, is
$\prod_i O_i(r_i,f_i)$. This is the second conclusion of the product formula
`Langlands.TraceFormula.piTwistedOrbitalIntegral` (a proof of
`PiTwistedOrbitalIntegralStatement`), applied with

- the measures $\mu_i$, the factor twists $\theta_i$ with their continuity, and the twist
  `piTwist θ`, which acts componentwise by definition (`fun _ _ => rfl`);
- the point $(\delta_{i,r_i})_i$, the factor centralizer measures
  `(L.atPoint i (γ i) (r i)).center` and the product centralizer measure
  `(L.atTuple γ r).center`, with their quotient measures;
- the compatibility fields `compatible` of `L.atPoint` and `L.atTuple`, and the product
  normalization `L.product γ r` of the centralizer measures;
- the functions $f_i$, continuous because they are locally constant
  (`SchwartzBruhat.continuous`), and the integrability field `L.integrable`.

The function $x\mapsto\prod_i f_i(x_i)$ of the product formula is $\otimes_i f_i$ by
definition.

## Orbital conjunct

Let $f_i$ and $h_i$ satisfy $S_i(\gamma_i,f_i)=T_i(\gamma_i,h_i)$ for all $i$ and
$\gamma_i$. The auxiliary theorem applies to `S`, whose twists `(θ i).toMonoidHom` are
continuous by hypothesis, and to `T`, whose twists `MonoidHom.id (Y i)` are continuous as
identities. It turns the two sides of $S(\gamma,\otimes_i f_i)=T(\gamma,\otimes_i h_i)$ into
$\prod_i S_i(\gamma_i,f_i)$ and $\prod_i T_i(\gamma_i,h_i)$, which agree factor by factor
(`Finset.prod_congr`).

## Character conjunct

Fix the data of the second conjunct, test functions $f_i$ and values $z_i$ with
`Match i (f i) (z i)` for every $i$. By the matching hypothesis, chosen for all $i$ at once
(`choose`), there are tests $h_i$ on $Y_i$ with $S_i(\gamma_i,f_i)=T_i(\gamma_i,h_i)$ for all
$\gamma_i$ and

$$
\sum_b p_{i,b}\,\Theta_{\rho_{i,b}}(h_i)=z_i .
$$

By the orbital conjunct, $S(\gamma,\otimes_i f_i)=T(\gamma,\otimes_i h_i)$ for every tuple
$\gamma$. The defining identity, applied to $\otimes_i f_i$ and $\otimes_i h_i$, therefore
rewrites the weighted twisted trace on the Levi as

$$
\sum_{b=(b_i)_i}\Big(\prod_i p_{i,b_i}\Big)\,
  \Theta_{\boxtimes_i\rho_{i,b_i}}\big(\otimes_i h_i\big),
$$

the character being taken for the product measure $\prod_i\kappa_i$. On the other side,
$\prod_i z_i=\prod_i\sum_b p_{i,b}\,\Theta_{\rho_{i,b}}(h_i)$, and `Fintype.prod_sum` expands
it as the sum over the same tuples $b$ of $\prod_i p_{i,b_i}\Theta_{\rho_{i,b_i}}(h_i)$. After
`Finset.prod_mul_distrib` it remains to show, for each tuple $b$,

$$
\Theta_{\boxtimes_i\rho_{i,b_i}}\big(\otimes_i h_i\big)=\prod_i\Theta_{\rho_{i,b_i}}(h_i).
$$

The ordinary character is the twisted distribution with endomorphism $1$
(`twistedDistribution_one`), and $1$ on the tensor product is the tensor product of the
identities (`PiTensorProduct.map_one`). The product formula
`Langlands.BaseChange.twistedDistribution_external_piTensor`, with the measures $\kappa_i$,
the representations $\rho_{i,b_i}$, their admissibility and $A_i=1$, gives
$\prod_i$ `twistedDistribution (κ i) (ρ i (b i)) _ 1 (h i)`, and `twistedDistribution_one`
turns each factor back into $\Theta_{\rho_{i,b_i}}(h_i)$.

The proof uses the parabolic `P`, the lift `w`, the measure `ν`, the isomorphism `α` and the
representations `π a` with their intertwiners `A a` only through the assumed defining
identity: the hypotheses `ν.map α = Measure.pi μ` and the compatibility of `α` with the
twists are not needed, because the identity is assumed directly in product coordinates.
