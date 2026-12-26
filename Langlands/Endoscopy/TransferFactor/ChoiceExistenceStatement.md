# Choices for the Weil transfer factor on a prescribed embedding

Let $F$ be a nonarchimedean local field of characteristic zero and $K$ a Galois
separable closure. Fix `Weil.IsQuasiSplitTransferData` as in
[`WeilRelativeStatements`](WeilRelativeStatements.md). In particular $q:W\to\Gamma$,
where $\Gamma=\operatorname{Gal}(K/F)$, is continuous with dense image. The dual groups
are pinned and the correspondence `Toral.IsTorusCorrespondence` concerns tori.

* `Weil.QuasiSplitChoiceExistsStatement` starts with maximal tori $i_T:T\to G$ and
  $i_H:T_H\to H$, an admissible isomorphism $f:T_H\to T$, and $\delta_H\in T_H(F)$.
  Put $\gamma_T=f(\delta_H)$, $\gamma=i_T(\gamma_T)$ and $\gamma_H=i_H(\delta_H)$.
  Assume `IsStronglyRegularPoint F K γ`, `D.s ∈ Set.range jH` and
  `Weil.IsRootArtinFamily q art iT`. There exist auxiliary data satisfying
  `IsQuasiSplitChoice` at $(\gamma_H,\gamma)$. The constructor in the conclusion starts
  with `T, iT, hT, TH, iH, f, δH`, including the given maximality proof `hT`.
* `Weil.QuasiSplitChoiceConjugateStatement` starts with **any** such choice `c` at
  `c.imageInG` strongly regular. For every $\gamma_G\in G(F)$ and $x\in G(K)$ with
  $x\gamma_Gx^{-1}=\gamma$, the same `c` satisfies `IsQuasiSplitChoice` at
  $(\gamma_H,\gamma_G)$. The Artin and range hypotheses are no longer needed once
  the initial choice is given.

These are statements. The following justification explains how the constructions of
R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann.
278 (1987), 219–271 (LS), supply the fields of [`IsQuasiSplitChoice`](Relative.md).
The two assertions separate the construction in §§1.3, 2 and 3 from the change of
rational representative in §3.4. Neither asserts uniqueness of the auxiliary data.

## The roots and the common dual torus

The fields `rational`, `admissible` and `point` follow from the rational splittings in
the transfer data, the given `IsAdmissibleEmbedding`, and the definition of $\gamma_H$.
Take its conjugating isomorphisms $e,e_H$ from the pinned tori to $T_K,T_{H,K}$.
Write $\tau=f_*e_{H*}=e_*\ell$ on cocharacters. Both $\tau$ and $e_*$ are
isomorphisms, so $\ell$ is one as well.

Transport the based root data of the pinnings by $e$ and $f_K e_H$ (LS §§1.3, 3.1).
Conjugation gives `IsRootDatumOf` for the first, the field `rootDatum`.
For each pinned $H$-root $\beta$, `Weil.endoscopicRootCorrespondence` in
[`WeilEndoscopicRootCorrespondence`](WeilEndoscopicRootCorrespondence.md) gives a
$G$-root $\alpha$ with
$$
  \ell(\beta^\vee)=\alpha^\vee,\qquad
  \langle\alpha,\ell y\rangle=\langle\beta,y\rangle.
$$
Thus both the roots and their coroots match, giving `rootSubpairing`
(`IsRootSubpairing`). Since $f$ is invertible, the transported roots of $H$ are
precisely the roots whose pullback by $f_K$ is a root of $H$. This is `rootsH`.
Index the pairings by `rootFinset` and `rootFinsetFrom` using these bijections and
transport the two bases too. The rational tori and the $F$-map $f$ give the
Galois compatibility of the roots, coroots and evaluation pairing (`IsGaloisRootPairing`).

For `dualTorus_eq` use this same $e_H$. The common embedding is
$$
  j(t)=j_H(t\circ\tau)=j_G(t\circ e_*),
$$
by `IsCompatibleDualTori.torus`. Choose $t_H$ with $j_H(t_H)=D.s$ and set
$s_T=t_H\circ\tau^{-1}$. This gives `sT` with the specified $j_H$ (LS §3.1).

## The two forms of χ-data and the $a$-data

For a root $\alpha$, let $E=F_\alpha$ and $B=F_{\pm\alpha}$ be the fixed fields
of the stabilizers of $\alpha$ and of its opposite pair. They are finite over $F$
since the torus splits over a finite Galois extension. Their multiplicative groups in
$K^\times$ are `rootFieldUnits` and `pmRootFieldUnits` of [Toral](Toral.md).
For `aDatum` (`IsADatum`, LS §§2.2–2.3) choose $1,-1$ on representatives of paired
asymmetric orbits. On a symmetric orbit $E/B$ is quadratic. Use $u-\tau_0(u)$
for $u\in E\setminus B$ and the nontrivial $\tau_0\in\operatorname{Gal}(E/B)$.
Galois transport is well defined and changes the sign at the opposite root.

For `chiDatum` (`IsChiDatum`, LS §2.5 (i)–(iii), §3.3) take trivial characters on
asymmetric orbits. In the quadratic case, local reciprocity gives a surjection
$B^\times\to\operatorname{Gal}(E/B)$ with kernel $N_{E/B}(E^\times)$. See
`Langlands.ClassFieldTheory.Local.Artin.geometricFiniteArtin_surjective` and
`geometricFiniteArtin_ker` in
[`FiniteArtin`](../../ClassFieldTheory/Local/Artin/FiniteArtin.md). The norm is
$y\tau_0(y)$, precisely `IsRootNorm`. Composing with the sign of the order-two
group therefore gives the character prescribed in `quadratic`. This use of finite
local reciprocity supplies the norm index independently of the given `art`.

Extend this character to $E^\times$. For a continuous extension, choose a small
open subgroup $U$ of $E^\times$ whose intersection with $B^\times$ lies in the
open kernel. Extend trivially on $U$ to $B^\times U$, then extend to the full
group by divisibility of $\mathbb C^\times$. The result is trivial on $U$.
Since $\chi_\alpha(y)\chi_\alpha(\tau_0 y)=\chi_\alpha(Ny)=1$, Galois transport
gives inversion at the opposite root. Values off the root fields can be filled with
$1$, as can entries indexed by nonroots.

`Weil.IsRootArtinFamily` uses `Cover.CoverDatum.ofRoots` for this inclusion and the
continuous map underlying $q$. Its witnesses for continuity of $q$, reductivity
and maximality are available from the fixed data and `hT`. The five conditions of
[`Cover.CoverDatum.IsArtinFamily`](../Cover/ChiParameter.md) concern the very same
`art` as the transfer data. On $W_\alpha=\{w:q(w)\alpha=\alpha\}$, `weilFix` for
these roots agrees with `plusStabilizer` by equality of the underlying characters.
Set $\chi^W_\alpha(w)=\chi_\alpha(\mathrm{art}(W_\alpha,w))$ there, giving
`chi_weilChi`. The five conditions work as follows.

* `field` puts the argument in $E^\times$, where the χ-data laws hold.
* `mul` gives multiplicativity there. Opposite roots have equal stabilizers, so the
  same evaluation also gives the inverse character.
* `continuous` gives continuity on $W_\alpha$ for the continuous choice just
  described. `moduleTopology F K` induces the usual topology on finite subextensions
  by their linear inclusions and linear retractions. The choice predicate itself
  only requires the algebraic character identities.
* `conjugate` and Galois transport identify the values at $w v w^{-1}$ and $v$
  for the roots $q(w)\alpha$ and $\alpha$.
* `transfer` puts the image of $v^2$ in $B^\times$ outside the norms whenever
  $q(v)\alpha=-\alpha$. In the index-two transfer the class is represented by
  $v^2$. The quadratic character therefore gives $\chi^W_\alpha(v^2)=-1$.

This gives `IsWeilChiDatum` on the full root set and by restriction on the
transported $H$-roots. Only the stated properties of the supplied Weil-side maps
are needed. Their construction for a particular Weil group is outside the assertions.

## The three value witnesses

**The two χ-embeddings and `deltaIIITwo` (LS §§2.1, 2.4–2.6, 3.5).**
Relabel the pinned simple root homomorphisms by the transported bases. Complete
`rootHom` and `rootHomH` by trivial homomorphisms away from the simple roots. The two
`IsLGroupSplitting` witnesses then supply `IsDualSplitting` for the common $j$
and the given sections $s_0,s_H$. For each side choose signed orbit representatives
and right transversals as in `IsChiChoice`. These sets are finite because the root
actions have finite image. For the quotient of the pair stabilizer by the root
stabilizer use $1$ and a sign-reversing element, taking both entries equal to
$1$ when the quotient is trivial.

For $q(w)=\sigma$, the conjugator of the pinned torus to the chosen torus differs
from its $\sigma$-translate by a normalizer element. Its Weyl element corrects the
pinned action to the actual action on $T$, also on the $H$-side since $f$ is
rational. The pinned complex groups provide the simple Tits representatives and
their products along reduced words (`IsDualTitsElement`). This gives
`IsGaloisWeylTwist`. Multiplying the section on the left by the Tits representative
and then by the image of `chiCochain` gives the two matrix functions $c_G,c_H$
of [`IsChiEmbedding`](ChiEmbedding.md).

Both pairs $(c_G(w),w)$ and $(c_H(w),w)$ lie in `L.group` by `D.le` and induce
the same automorphism of $j(\widehat T)$. Thus $c_H(w)c_G(w)^{-1}$ belongs to
the dual group and centralizes this torus. By `IsDualSplitting.centralizer_le` it is
$j(b(w))$ for some $b(w)$. This comparison is the equation in
`IsDeltaIIITwoCocycle`. The `pairing` field of the torus correspondence at $T$
gives `IsTorusPairing`. Evaluating `pair T b` at `Abelianization.of γT` supplies
[`IsDeltaIIITwoValue`](DeltaIIITwo.md).

**The fixed dual point (LS §3.1).** Apply `EndoscopicDatum.conj` to
$(c_H(w),w)$ in `D.group`. Since $j(s_T)=D.s$, the action just computed gives
$$
  j(q(w)s_T)=c_H(w)\,D.s\,c_H(w)^{-1}=D.\mathrm{cocycle}(w)^{-1}\,j(s_T).
$$
By `D.isCocycle` the quotient is central in $\widehat G$. Such a torus element
acts trivially on the simple root groups of $\widehat G$, so its character on
$X_*(T)$ kills the simple coroots of $G$. They generate the image of
$X_*(T_{\rm sc})$, since the derived cover is simply connected. The restriction
`scRestriction` is therefore fixed by $q(W)$, and by all of $\Gamma$ since the
action on the lattice factors continuously through a finite quotient. This gives
the `fixedDual` point $\kappa$ used in both remaining terms.

**`deltaI` (LS §§2.1–2.3, 3.2).** Use `choiceWithTorus` to retain the specified
derived cover and take the preimage $T_{\rm sc}$ of $T$. Pullback identifies
the roots with those of the cover, so the `aSc` values in `IsDeltaIValue` are
well defined. For the rational splitting `dsc` choose $h$ carrying the pinned
torus onto $T_{\rm sc}$. Form the product $x(\sigma_T)$ of coroot values of
the $a$-data over positive roots made negative by $\sigma_T^{-1}$.
`splittingTorusPart` is this product transported by $h$. For the Weyl element
of $h^{-1}\sigma(h)$ take its Tits representative $n_\sigma$.
LS Lemmas 2.1.A and 2.2.A cancel the multiplication defects in $x(\sigma_T)n_\sigma$.
Consequently $h x(\sigma_T)n_\sigma\sigma(h)^{-1}$ is a torus cocycle
(`IsSplittingCocycle`). These choices involve finitely many algebraic points and
a finite root action, so the cocycle is locally constant. Its class supplies
`IsSplittingInvariant`, and [`exists_isDeltaIValue`](SplittingInvariant.md)
pairs it with $\kappa$.

**`deltaIIIOne` (LS §3.4).** At the initial image use $h=1$ and the trivial
cocycle in `IsInvariantCocycle`. This gives `IsInvariantClass` and
[`exists_isDeltaIIIOneValue`](Invariant.md) gives the required witness. The sign
convention in `IsDeltaIIIOneValue` makes the value the inverse of the pairing,
which here is $1$.

For the second statement, `Weil.choiceCentralizerLeTorus` puts the centralizer
of the image in $T(K)$. Since $K$ is algebraically closed in characteristic
zero, $G(K)=T(K)\operatorname{im}(G_{\rm sc}(K))$ by the central isogeny from
the connected center times the simply connected cover. Multiply $x$ on the
left by a suitable element of $T(K)$ and lift the product to $h\in G_{\rm sc}(K)$.
It still conjugates $\gamma_G$ to $\gamma$. Rationality of the two points
implies $h\sigma(h)^{-1}$ maps into the centralizer of $\gamma$, hence lies
in $T_{\rm sc}(K)$. It is a locally constant cocycle since $h$ is defined over
a finite extension. Use its class and the **same** $\kappa$ in
`IsDeltaIIIOneValue`. This is the only field of `IsQuasiSplitChoice` involving
$\gamma_G$. The stored point remains $\delta_H$, so `c.image` remains
$\gamma_T$ even when the new rational point lies outside $i_T(T(F))$.

## Specialization to rigid factors

Consider the Weil formulations of the two trivial-twist comparisons for
[`IsRigidFactorTerms`](../Rigid/TransferFactor.md). Use `Weil.IsQuasiSplitTransferData`
and require `Weil.IsRootArtinFamily q art iS` for every relevant maximal torus
$i_S:S\to G$. This last condition is an explicit input about `art`.

* The terms supply $i_S,i_H,f,\delta_H$, maximality, `IsIso f`,
  `IsAdmissibleEmbedding`, and the two image equalities. Their bijection from
  $S(K)$ to the point centralizer agrees with $i_S$ after inclusion in $G(K)$.
  Its surjectivity and its image in the centralizer give exactly the two directions
  of `IsStronglyRegularPoint` at the initial $\delta$. For the trivial twist,
  `StableConjugate.conj_eq` gives a conjugator from $\delta$ to the other
  rational point. Its inverse has the orientation of the second statement.
* For the ordinary factor use $D$. `IsRefinedEndoscopicDatum.image` supplies a
  preimage of `D.s` under the very $j_H$ appearing in the fixed data.
* For the prime Whittaker normalization use $D'$.
  [`IsWhittakerNormalizedPrime`](Whittaker.md) supplies `IsInverseDatum D D'`.
  The equality `D'.group = D.group` transports `dualH`, the only field of the
  Weil data that refers to the datum. Since `D'.s = D.s⁻¹`, the inverse of the
  preceding preimage works under the same $j_H$. All root and Artin inputs
  are unchanged.

These specializations describe how to obtain choices under the indicated Weil
hypotheses. The conclusions here concern the existence and reuse of choices only.
