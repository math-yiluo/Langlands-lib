# The global coefficients $\iota(G,G')$ of realized elliptic data

This module attaches to a realized elliptic endoscopic datum of a setting
`S : Setting F` (`Langlands.Endoscopy.Global.Setting`) the Library's global data
`Langlands.Stabilization.Coefficient.GlobalData F D.datum`, built from the actual groups
$G^*$ and $G'$, their centres and the untwisted action. It defines the coefficient
$\iota(G,G')$ on the classes of $\mathcal E_{\rm ell}(G)$
(`Langlands.Endoscopy.Global.EllipticData`) through the Library's `arthurCoefficient`,
which follows Arthur, *The Endoscopic Classification of Representations* (2013),
(3.2.4). It also specializes the Library's comparison statement
`ArthurKottwitzCoefficientStatement` (module `Langlands.Stabilization.Coefficient.Ordinary`)
to these data. These are the coefficients $\iota(G,G')$ of the global stabilization in
Arthur, *A stable trace formula I* (J. Inst. Math. Jussieu 1, 2002), §4.

## The algebraic fundamental group

For a connected reductive group $G$ over a number field $F$, `fundamentalGroup F G K hG`
is $\pi_1(G)=X_*(T)/X_*(T_{\rm sc})$ for the chosen maximal torus $T$, with
$K=\bar F$. `fundamentalGroup_finite` proves that it is a finitely generated
$\mathbb Z$-module, as a quotient of the cocharacter lattice of the split torus
$T_{\bar F}$. `fundamentalGroupGalois_ker_isOpen` proves that the kernel of the Galois
action on $\pi_1(G)$ is open: the Galois action on $X_*(T)$ is trivial on the fixing
subgroup of a finite extension (`torusLatticeGaloisContinuity`), and it descends to the
quotient.

## Character coordinates on the dual centre

For a dual model `dm : DualModel F G L` (`Langlands.Stabilization.Elliptic.DualModel`), the
structure `CentreCoordinates hG dm` is an isomorphism `eval` of the centre $Z(\widehat G)$
of the matrix dual group (`Langlands.Endoscopy.Data.center L`) with the group of
characters of $\pi_1(G)$, subject to three conditions:

- `compatible`: it is normalized by the dual torus embedding of the chosen torus. If
  $z=\hat\xi_T(t)$ for $t\in\mathrm{Hom}(X_*(T),\mathbb C^\times)$, then $z$ takes the
  value $t(\nu)$ on the class of $\nu\in X_*(T)$.
- `inducing`: it is a homeomorphism onto its image for the topology of pointwise
  convergence.
- `action`: conjugation by an element of the Galois form of the L-group over $\sigma$
  corresponds to the Galois action of $\sigma$ on $\pi_1(G)$.

This is the identification of the character group of $Z(\widehat G)$ with $\pi_1(G)$ as a
Galois module (compare Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke
Math. J. 51 (1984), §1). `CentreCoordinatesStatement` asserts that every dual model of a
connected reductive group over a number field admits character coordinates. This file
states it and does not prove it; the results below that need coordinates take them, or
this statement, as hypotheses.

The coordinates are unique. `center_le_range_embed` shows that $Z(\widehat G)$ lies in
the image of every dual torus embedding, because the image is its own centralizer in
$\widehat G$ (`IsDualEmbedding`). Every central element is therefore some $\hat\xi_T(t)$,
and on it `compatible` fixes the coordinates. Hence `CentreCoordinates.eval_eq`,
`CentreCoordinates.eq` and the `Subsingleton` instance.

`CentreCoordinates.toCentreModel` turns coordinates into the Library's `CentreModel` for a
group $B$ over a Weil-type group $W$ with a projection $p$ to the Galois group. It needs a
subgroup $Z$ equal to $Z(\widehat G)$, and the condition that each element of $B$ acts on
$Z(\widehat G)$ by conjugation as some element of the Galois form over its projection. The
module is $\pi_1(G)$ with its Galois action.

## The global data of a realization

Let `R : Realization D` realize a datum $D$ by a quasi-split group $G'$ with Galois form
`R.galoisL` of its L-group.

- `Realization.centreH_eq`: the endoscopic dual centre `centreH D.datum` of the Library
  is the centre of the dual group of `R.galoisL`, since both have dual group
  $\widehat G'$ (`R.dual_eq`).
- `Realization.outer_centre`: an element $(x,w)$ of $\mathcal G'$ acts on $Z(\widehat G')$
  as the element $g$ of the Galois form of ${}^LG'$ over the projection of $w$. The
  realization gives $x\,y\,x^{-1}=(gh)\,y\,(gh)^{-1}$ on $\widehat G'$ with
  $h\in\widehat G'$, and $h$ commutes with the centre.
- `Realization.globalData hE cG cH` is the Library's `GlobalData F D.datum` for an
  elliptic datum, built from character coordinates `cG` of $G^*$ (for the dual model of
  the setting) and `cH` of $G'$ (for the dual model of the realization). Its parts are:
  - the cocycle condition of $D$ and the dense projection $W\to\mathrm{Gal}(\bar F/F)$
    of the setting;
  - the centre models of $Z(\widehat G)$ and $Z(\widehat G')$ with modules $\pi_1(G^*)$ and
    $\pi_1(G')$; the centre of the pulled-back L-group is that of the Galois form
    (`center_weilPullback`);
  - the twist: since the datum is ordinary, the twisting automorphism `pull` and its
    descent `θ` are identities, and the semisimplicity condition holds trivially.
- `Realization.coefficient hE cG cH` is `arthurCoefficient (R.globalData hE cG cH)`.
  `Realization.coefficient_congr` proves that it depends neither on the coordinates
  (they are unique) nor on the ellipticity proof.

## Comparison with Kottwitz's coefficient

The Library's `ArthurKottwitzCoefficientStatement` concerns standard data, whose cocycle
is the constant $1$. Under the hypotheses `L.IsReductiveModel` and
`HasDiagonalCartan D.dual`, it asserts among its conclusions that `arthurCoefficient`
equals `kottwitzCoefficient`, the expression $\tau(G)\tau(G')^{-1}|\mathrm{Out}_G(G')|^{-1}$
in central coordinates, and that the latter is positive.

- `coefficients_of_cocycle_eq_one` extracts these two conclusions for a datum whose
  cocycle is literally $1$.
- `Realization.coefficient_eq_kottwitz` specializes them to `R.coefficient`. Its
  hypotheses are the comparison statement, ellipticity, character coordinates, a trivial
  global cocycle `D.cocycle = 1`, `S.L.IsReductiveModel`, and a diagonalizable Cartan
  subgroup of $\widehat G'$ (`HasDiagonalCartan D.datum.dual`).

## The coefficient on $\mathcal E_{\rm ell}(G)$

- `Setting.RealizedRepresentative c` consists of a representative datum of the class
  $c\in\mathcal E_{\rm ell}(G)$ (with its relevance and ellipticity and the equation of
  its class), a realization, and character coordinates on the two dual centres. Its
  coefficient is `RealizedRepresentative.coefficient`.
- `Setting.iota S c` is $\iota(G,G')$ on $\mathcal E_{\rm ell}(G)$: the coefficient of a
  chosen realized representative, and $0$ if the class has none.
- `nonempty_realizedRepresentative` proves, under `CentreCoordinatesStatement`, that every
  class has a realized representative. Relevance provides a realized equivalent datum,
  which is again relevant and elliptic and lies in the same class.
- `RealizedRepresentative.coefficient_eq_of_eq` proves that two realized representatives
  with the same datum and realization have the same coefficient.
- `Setting.CoefficientIndependenceStatement S` asserts that the coefficient of a realized
  representative depends only on its class, that is, on neither the representative datum
  nor its realization. This file states it and does not prove it.
- Under the independence statement, `iota_eq` identifies `S.iota c` with the coefficient
  of any realized representative.
- `iota_eq_kottwitz` gives the Kottwitz form of `S.iota c` and its positivity for a
  realized representative with trivial global cocycle, under the hypotheses of
  `Realization.coefficient_eq_kottwitz`.
