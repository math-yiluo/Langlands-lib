# The quadratic norm character and its central epsilon value

`Langlands.Endoscopy.SU21.normSign` proves
[`NormSignStatement F E TF TE`](NormSign.md) for every quadratic tower
$\mathbf Q_p\subset F\subset E$ of finite extensions, with $F$ and $E$ in
independent universes. The statement records the quadratic character and the
sign of the induction constant of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.7, Proposition 2.7.4 and its proof, printed
pp. 60–62 (registered PDF `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof below uses local class field theory through the Library's finite
local Artin map, and Tate's dual and scaling identities for the abelian
epsilon factor. The module-topology hypothesis of the statement is not used.

## The sign of a group of order two

For a group $G$ with `Nat.card G = 2`, `mul_eq_one_of_card_eq_two` shows that
two nontrivial elements multiply to one: both equal the unique nontrivial
element $g$, and $g^2=g^{|G|}=1$. Hence `twoSign` — the map sending $1$ to
$1\in\mathbf C^\times$ and every other element to $-1$ — is a homomorphism
$G\to\mathbf C^\times$. Its value is $1$ exactly at the identity
(`twoSign_eq_one_iff`, using $-1\ne1$ in $\mathbf C^\times$,
`units_neg_one_ne_one`), and its square is $1$ (`twoSign_sq`).
Two facts about complex units are recorded: a unit $u$ with $u^2=1$ and
$u\ne1$ equals $-1$ (`eq_neg_one_of_sq_eq_one`, from
`mul_self_eq_one_iff`), and a unit with $u^2=1$ has absolute value one
(`norm_eq_one_of_sq_eq_one`).

## Existence and uniqueness of the norm character

`existsUnique_isNormSign K L` treats a quadratic extension $L/K$ of
characteristic-zero nonarchimedean local fields (in any universes, with any
finiteness instance). Since $K$ has characteristic zero, $L/K$ is separable,
hence Galois (Mathlib's `Algebra.IsQuadraticExtension.isGalois`), and
$\mathrm{Gal}(L/K)$ is cyclic (`Algebra.IsQuadraticExtension.isCyclic`), so
the extension is abelian (`IsAbelianGalois.of_isCyclic`). Its Galois group
has `Nat.card` equal to $[L:K]=2$ (`IsGalois.card_aut_eq_finrank`), so it is
finite and nontrivial.

Let $\varphi$ be the geometric local Artin map
[`geometricFiniteArtin K L`](../../ClassFieldTheory/Local/Artin/FiniteArtin.md),
a continuous homomorphism $K^\times\to\mathrm{Gal}(L/K)$ that is surjective
(`geometricFiniteArtin_surjective`) with kernel `normSubgroup K L`
(`geometricFiniteArtin_ker`). Put $\eta=\mathrm{sign}\circ\varphi$ with the
sign `twoSign` of the order-two Galois group. It is continuous because
$\mathrm{Gal}(L/K)$ is finite, so its Krull topology is discrete (Mathlib's
`krullTopology_discreteTopology_of_finiteDimensional`). Then:

* $\eta(a)=1$ iff $\varphi(a)=1$ iff $a\in N_{L/K}(L^\times)$;
* $\eta(a)^2=1$ for all $a$;
* $\eta\ne1$: choose $g\ne1$ in the Galois group and $a$ with
  $\varphi(a)=g$; then $\eta(a)\ne1$.

So $\eta$ satisfies `IsNormSign L η`. For uniqueness let $\eta'$ also
satisfy it, and compare at $a\in K^\times$. If $a$ is a norm, both values are
$1$. Otherwise both values are units of square one different from $1$,
hence both are $-1$.

## Unitarity

Every $\eta$ with `IsNormSign` has $\eta(a)^2=1$, so
$|\eta(a)|=1$ by `norm_eq_one_of_sq_eq_one`.

## The central epsilon value

Fix the data `TF` of $F$, a quasicharacter $\eta$ with $\eta(a)^2=1$ for all
$a$, a nontrivial continuous unitary additive character $\psi$ of additive
conductor $n$ (`TF.additiveConductor ψ`), and a Haar measure $dx$ self-dual
for $\psi$. Write $q$ for the residue cardinality and
$L(\psi)=$ `quadraticLambda TF η ψ dx` $=\epsilon(1/2,\eta,\psi,dx)$,
which is the explicit expression `epsilonAt` at the uniformizer unit, the
multiplicative conductor of $\eta$ and the additive conductor $n$.

**Mass of the integers.** `integerRing_toReal_of_isSelfDual` shows that the
integers $\mathcal O$ have real mass $q^{-n/2}$ under $dx$. It applies the
self-dual clause of the Fourier normalization theorem
[`LocalFactors.padicFourierNormalization`](../../LocalFactor/Harmonic/NormalizationProof.md),
whose hypothesis is the Fourier inversion identity contained in
`IsSelfDual ψ dx`, rewritten from the plus-sign transform of
`HarmonicAnalysis.fourierIntegral` into Mathlib's `Fourier.fourierIntegral`
for $\psi^{-1}$. Consequently $dx(\mathcal O)\cdot dx(\mathcal O)=q^{-n}$.

**Duality.** Tate's dual identity
[`epsilonAt_mul_epsilonAt_inv`](../../LocalFactor/Abelian/GaussDual.md),
applied with both measures equal to $dx$ and at $s=1/2$, gives
$$
\epsilon(1/2,\eta,\psi,dx)\cdot\epsilon(1/2,\eta^{-1},\psi^{-1},dx)=1,
$$
the second factor taken at the same conductor levels. Here $\eta^{-1}=\eta$
because $\eta(v)^2=1$, and $\psi^{-1}$ is the character
$x\mapsto\psi(-x)$, that is `ψ.scale (-1)`. The element $-1$ has order zero
($\operatorname{ord}(-1)+\operatorname{ord}(-1)=\operatorname{ord}(1)=0$), so
by `additiveConductor_scale` ([Scaling](../../LocalFactor/Abelian/Scaling.md))
`ψ.scale (-1)` has the same additive conductor $n$. The second factor is
therefore exactly $L(\psi(-\,\cdot))$, and
$$
L(\psi)\,L(\psi(-\,\cdot))=1 .
$$

**Scaling.** The scaling identity
[`TateRecovery.epsilon_scale`](../TateScale.md) with $a=-1$ and $s=1/2$
states
$\epsilon(1/2,\eta,\psi(-\,\cdot),|{-1}|^{1/2}dx)
=\eta(-1)\,|{-1}|^{0}\,\epsilon(1/2,\eta,\psi,dx)$.
Since $\operatorname{ord}(-1)=0$ the normalized absolute value of $-1$ is
$1$, so the scaled measure `scaledHaar TF dx (-1)` has measure $dx$, and the
factor `absPower (-1) 0` equals $\exp 0=1$. Thus
$$
L(\psi(-\,\cdot))=\eta(-1)\,L(\psi).
$$

**Conclusion.** Combining, $\eta(-1)\,L(\psi)^2=1$. Hence $L(\psi)\ne0$, and
since $\eta(-1)^2=1$,
$L(\psi)^2=\eta(-1)^2L(\psi)^2=\eta(-1)\,\bigl(\eta(-1)L(\psi)^2\bigr)
=\eta(-1)$ (in Lean, a `linear_combination` of the two identities). Together with the scaling relation these are the three epsilon
assertions, proved in `quadraticLambda_spec`.

## Assembly

`normSign` introduces the instances fixed by the statement (topology,
valuation relation and local-field structure of `TF`, characteristic zero,
and finite dimensionality of $E$ over $F$), then supplies
`existsUnique_isNormSign`, unitarity from `norm_eq_one_of_sq_eq_one`, and
`quadraticLambda_spec` for every $\eta$ with `IsNormSign E η`.
