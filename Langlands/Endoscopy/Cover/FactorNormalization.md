# Pinning and Whittaker normalization of the cover comparison

`Langlands.Endoscopy.Cover.FactorNormalizationStatement` combines a rule at a
single admissible choice with an elliptic $\mathrm{SL}_2$ calculation.

## The prime factor at one choice

Use Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§§4.2–4.3, pp. 61–63, (4.3.3)–(4.3.4), and §4.5, Proposition 4.5.1 and
Remark 4.5.2, pp. 65–66. The classical convention is Kottwitz–Shelstad,
*On splitting invariants and sign conventions in endoscopic transfer*, §§5.1,
5.5, (5.5.2). In the ordinary quasi-split case `IsInverseDatum D D'` puts
$s^{-1}$ in the datum used to evaluate the Langlands–Shelstad product.
The factors in `TransferFactor.NormalizationStatements` implement §§3.2–3.7
of Langlands–Shelstad, *On the definition of transfer factors*.

`PinningChangeLaw` uses the nonarchimedean setting of `TransferFactor.Whittaker`.
The same `QuasiSplitChoice` $c$ must be admissible for $D'$ with both rational
splittings $d,d'$ of the simply connected cover, at the same pair with strongly
regular $\gamma_G$. The other data, including the embedding, remain fixed.
Write $f_d$ for `pinnedWithoutIV`, the four-term product including
$\Delta_{III_1}$, and $g_d$ for `deltaZero`. Then $g_d=f_d R$ with
$R=\Delta_{IV}$ from `deltaIVOf`. In particular the convention of (4.3.3)
can be used without dividing by $R$.

For the torus $T_{\mathrm{sc}}$ of `choiceWithTorus`, the statement gives
splitting classes $x,y$ for $d,d'$ respectively, in the sense of
`TransferFactor.IsSplittingClass` from `Data.SplittingPairing`, and a fixed
point $\kappa$ restricting $c.sT$ to the cocharacters of that torus.
The image of $c.sT$ is $s^{-1}$. The multiplier `pinningRatio` satisfies

$$
m=\frac{\Delta_I(d')}{\Delta_I(d)}=\langle y/x,\kappa\rangle,
\qquad \langle y/x,\kappa^{-1}\rangle=m^{-1},\qquad
f_{d'}=m f_d,\quad g_{d'}=m g_d.
$$

This evaluates the change via the actual splitting classes representing the
selected values. It does not identify their quotient with an adjoint boundary
class or assert independence of witnesses for a splitting invariant.

## The lifts and the common multiplier

Take extensions $C:E\to B$ and $P:Y\to B$ as in `Cover.Descent`, a character
$\mu_1$ on their pullback, and $p=(e,y)$ on the pullback. The homomorphism
$j:Y\to H(F)$ specifies the classical argument $j(y)=\gamma_H$. It can be
the identity when the classical group is the auxiliary group, or the projection
for a factor on the base. With $\gamma_G$ fixed, let $z=\Delta_x(e)$ and
$b=\mu_1(p)$. The comparison $f_d=zb$ is equivalent to $f_{d'}=(mz)b$,
and likewise with $R$ restored on both sides. The new cover value is uniquely
forced by the comparison before restoring $R$, and afterwards when $R\ne0$.
The normalization argument applies to every character, in particular to those
satisfying `IsComparingCharacter`. It transports a comparison and does not
construct that character or prove the initial comparison.

Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §5.3, pp. 64–65,
and (4.3.4) use the same input $\varepsilon=\varepsilon_L(V,\psi)$ on both
sides. At this choice multiplication by $\varepsilon$ gives the normalized
comparison, including evaluation at $j(y)$ of any function satisfying
`IsWhittakerNormalizedPrime` when $R$ is restored. The latter predicate is
used only for this evaluation. If $\varepsilon' m=\varepsilon$, the two
normalized values are unchanged under the simultaneous change. No existence
of a normalized function, choice independence, or root-number formula is
assumed for the per-choice comparison transport.

## The elliptic calculation

`EllipticNormalizationLaw` uses the quadratic extension model of
`EllipticSL2.Auxiliary`, with `LocalClasses`, χ-data and the inverse character
relation on the norm-one torus. Its pullback writes the auxiliary lift first.
For pinning $t\mapsto bt$, both `pinnedAuxiliary` and `pinnedRoot` acquire
$m=\kappa_{E/F}(b)$, implemented by `normWeight`. The convention of
`EllipticSL2.CoverFactor` is $\varepsilon=L^{-1}$. Replacing $L$ by $mL$
preserves both normalized factors and their comparison with `auxiliaryMu`
for each twist $\rho$. This is an identity in the scalar parameter $L$.
It does not compute an Artin epsilon factor.
