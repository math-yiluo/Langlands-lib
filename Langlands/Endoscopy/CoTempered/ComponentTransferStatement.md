# Two exponent implications on the full group

`ComponentTransferStatement` isolates the full-group implications needed in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma
7.2.3 p. 125 and Appendix C.1–C.2 pp. 165–168 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
It is a derived conditional statement. Both implications concern real
determinant twists of irreducible unitary supercuspidal GL factors in actual
irreducible tensor subquotients of normalized Jacquet modules.

Let $F$ be a nonarchimedean local field and $E/F$ a finite extension with
its module topology and compatible local field data. Let $G$ be a locally
compact Hausdorff totally disconnected topological group with classical
parabolics $C$. Assume `ComponentSystem` for an open index-two subgroup $H$.
The rational realization $D$ identifies **$H$** with connected reductive
rational points over $F$. In the even orthogonal application $E=F$ and $H$
is the special orthogonal subgroup. `Charts.cut` supplies `CutData` at the
intersection of every specified full maximal proper parabolic with $H$.
The type of this intersection can have more than one omitted simple root.

1. For irreducible $\pi$, assume `D.TemperedRestriction π`. Every irreducible
   subquotient of $\pi|_H$, transported to the rational points, satisfies
   `IsNormalizedExponentTempered`. Then `C.CasselmanNonnegative T π` holds.
   Every indicated exponent $s$ is nonnegative.
2. Assume also `Charts.Opposition`. Each full maximal proper parabolic has
   a full maximal proper partner admitting a chart opposed to the given one
   in the sense of `CutData.Opposed`. The partner can use a different terminal
   flag. For irreducible admissible $\pi,\pi'$ assume `D.AubertRestriction π π'`.
   Each irreducible subquotient $X$ of $\pi|_H$ has an irreducible partner
   $Y$ in $\pi'|_H$ for which `D.IsAubertDual X Y` holds, including the signed
   rational class identity with sign determined by the support of $X$.
   Then `C.AubertExponentReflection T π π'` holds. An occurrence of exponent
   $s$ for $\pi$ implies an occurrence of exponent $-s$ for $\pi'$.

The restriction hypotheses are the respective inputs from temperedness and
Aubert duality on the full group. There is no assumption of irreducibility of
the restriction, and no choice of a unique residual constituent. The first
implication uses no opposition hypothesis. Neither implication asserts the
converse criterion or a multiplicity formula.
