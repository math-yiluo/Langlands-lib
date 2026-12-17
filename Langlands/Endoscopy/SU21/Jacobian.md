# Two changes of variables for the intertwiner

`Langlands.Endoscopy.SU21.JacobianStatement F E` expresses the measure
changes in the proof of Proposition 2.7.4 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §2.7, printed p. 61. The registered
PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Take a quadratic extension of characteristic-zero nonarchimedean local
fields, with explicit separability, finite dimensionality, module topology
and Borel measurable spaces. Write $dx$ and $dy$ for additive Haar measures
on $E$ and $E_0$. Use the Borel structure on $E^\times$ and
$d^\times x=dx/|x|_E$ from `TateRecovery.multiplicativeMeasure`.
Put $z=1+y$ and $X=-2/\overline{xz}$. The [Bruhat substitutions](Bruhat.md)
induce maps from $E^\times\times E_0$ into $E\times E_0$ given by
$$
 S(x,y)=(x,x\bar x y/2),\qquad T(x,y)=S(X,y).
$$
The statement requires measurability of `scalePair` ($S$) and `substPair`
($T$) and the pushforward identities
$$
 S_*\bigl(|2|_E^{-1/2}|x|_E^2\,d^\times x\,dy\bigr)
 =dx\,dy=
 T_*\bigl(|2|_E^{3/2}|xz|_E^{-2}\,d^\times x\,dy\bigr).
$$
The exponent $2$ in the first density accounts for the scalar action on
the $F$-line and the change from additive to multiplicative measure. The
second density replaces $|x|_E$ in the first by $|2|_E/|xz|_E$.
All absolute values use residue normalization. This form of the two
substitutions includes residue characteristic two and is independent of
the inducing characters and section.
