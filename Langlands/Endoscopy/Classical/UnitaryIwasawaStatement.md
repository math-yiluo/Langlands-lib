# Compact models for p-adic unitary groups

`Langlands.Endoscopy.QuasiSplitUnitary.UnitaryIwasawaStatement.{u,v}` is an existence statement. Fix a prime $p$, fields `F : PadicField.{u} p` and `E : PadicField.{v} p` and a quadratic $F$-algebra structure on $E$ compatible with their $\mathbf Q_p$-algebra structures. Allow any `b : SplitBC.Family`, `n : ℕ` and `c : EvenOrthogonal.Cuts n`. Write $G$ for the signed unitary group `points F E b n`, of dimension $2n$ on the defining space for `.sp` or $2n+1$ for `.oddSO`. The parabolic $P$ of `standardParabolic F E b c` stabilizes the coordinate flag with dimensions in `c.ends`. Write $w$ for `(jacquetCell F E b c).long`.

The proposition asks for a subgroup $K\le G$ with the four properties of `GenericIntertwining.JacquetCell.CompactModel` in `ClassicalIwasawaStatement`. It is compact and open in the matrix topology, contains $w$, and satisfies

$$\forall g\in G,\quad \exists a\in P,\ \exists k\in K,\quad g=ak.$$

The choice of $K$ can depend on the flag and the extension. This includes ramified and dyadic extensions. `UnitaryJacquetCell` proves compactness, openness and containment of $w$ for the standard integral subgroup. The statement leaves the choice of a subgroup satisfying all four properties open. No Iwasawa decomposition is proved here.

## Origin

This is the unitary specialization of the Library's compact model condition for the parabolic and integration coordinates of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17, §§1.7–1.8 pp. 23–27 and A.3 p. 142, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The condition collects the geometric inputs for compact restriction and the specified Jacquet representative.
