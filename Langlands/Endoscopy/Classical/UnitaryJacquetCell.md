# Standard p-adic unitary Jacquet cells

The definitions in `Langlands.Endoscopy.QuasiSplitUnitary` take `F : PadicField p` and `E : PadicField p` with a quadratic `F.Carrier`-algebra structure on `E.Carrier`. The topology arguments use `IsScalarTower (Padic p) F.Carrier E.Carrier`. Open the scopes `Langlands.PadicField.CanonicalLocalField` and `Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints` for the field and group instances. The parity parameter `b : SplitBC.Family` selects dimension $2n$ for `.sp` and $2n+1$ for `.oddSO`. In both cases `points F E b n` is unitary. The flag parameter `c : EvenOrthogonal.Cuts n` specifies any subset of the dimensions $1,\dots,n$.

## Group and topology

The quadratic extension is Galois in characteristic zero. Its automorphism group has order two, so `conjugation F E` is the unique nonidentity automorphism and its square is the identity. It is continuous by restricting its linear map to $\mathbf Q_p$ and using the module topology. The signed form of `UnitaryParabolic` gives the group $G$ inside $\mathrm{GL}_{d}(E)$ by the equation ${}^t\overline g J''_d g = J''_d$.

`isClosed_points` uses its equivalent description as the fixed points of the continuous pinned twist. The matrix topology therefore gives local compactness by closed embedding. Total disconnectedness passes to the subspace and each identity neighborhood contains the inverse image of an ambient open subgroup. The measurable structure is Borel.

## Blocks and the open cell

`standardParabolic F E b c` restricts the general linear block subgroups to $G$. By `mem_standardParabolic`, $P$ is exactly the stabilizer of the specified coordinate flag. The block diagonal matrices in $G$ form $M$, and the upper block triangular matrices with identity diagonal blocks form $N$. The semidirect product is the restriction proved in `UnitaryParabolic`. Both $P$ and $N$ are closed by inverse image. The projection to $M$ is continuous by restriction of the general linear projection, which factors through extraction and reassembly of the diagonal blocks.

For `jacquetCell F E b c`, the ambient $U$ is the upper unitriangular subgroup in $G$. The opposite radical $\bar N$ has the lower block triangular description with identity diagonal blocks. Write $w$ for the signed representative of $w_\ell w_\ell^M$ from `UnitaryWeyl`. The self-dual block sizes give a reversal of blocks, and `long_isReversing` gives

$$n\in N\quad\Longleftrightarrow\quad w^{-1}nw\in\bar N.$$

Thus the domain $N'=w\bar Nw^{-1}$ in §1.8 is $N$ itself and lies in $U$. `isOpenEmbedding_parabolic_mul_opposite` uses the trivial intersection of the general linear factors, their stability under taking factors of a unitary product (`fixedCellFactors`), and arbitrarily small decomposed subgroups of the ambient general linear group (`SplitBC.exists_parabolic_mul_opposite`). The multiplication criterion in `GenericIntertwining.CellCriteria` then gives the open embedding $P\times\bar N\to G$. Conjugating the second coordinate and translating on the right gives `isOpenEmbedding_cell` for $(a,n)\mapsto aw^{-1}n$.

Closedness of $N$ supplies local compactness for the default `Measure.haar`. The variant `jacquetCellWithHaar` accepts any specified Haar measure on $N$, allowing the normalization determined by a splitting and self-dual measure in §1.2 when supplied. The default choice carries no assertion of that normalization.

## Integral subgroup

`integralModel F E b n` consists of the unitary matrices whose entries and inverse entries lie in the valuation ring of $E$. The integral subgroup in the ambient general linear group is open and compact by openness and compactness of this ring. Pullback along the closed embedding of $G$ preserves both properties. By `long_mem_integralModel` the representative belongs to this subgroup. These results use no unramifiedness assumption or restriction on the residue characteristic. The decomposition $G=PK$ is a separate assertion.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17 (standard subgroups and measures), §§1.7–1.8 pp. 23–27 (representative and integration domain), A.3 p. 142 (unitary form and splitting), `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The subgroup and topology arguments above derive the matrix realization for the Library's `GenericIntertwining` interface.
