# The second term on the Galois orbits of indivisible restricted roots

`RestrictedRootsStatement` gives independence of representatives for the twisted root product and computes the ratio of the products for two systems of χ-data. Negation induces an involution on Galois orbits. One can select one orbit per pair and choose lifts of the norm values. Every such selection and family of lifts gives the same ratio formula.

## The product

`RestrictedRoots F` takes a Galois extension $K/F$, an additive group with Galois action, a finite Galois and negation stable set $R$ excluding zero, and [a-data](../TransferFactor/Toral.md). The intended $R$ consists of the **indivisible** restricted roots. For $\alpha\in R$ supply the type-two flag, dual norm value $s_\alpha$ and root norm value $z_\alpha$. The first two are Galois invariant and the last is equivariant. Negation preserves the flag and inverts both norm values. The only regularity test here is nonvanishing of the selected character argument.

Given χ-data, `term` forms the [root factor](../SimultaneousTransfer/Bifactor.md) over the fixed field $F_\alpha$ of the stabilizer of $\alpha$. The [finite root field and character](../TransferFactor/MWRoot.md) exist even for an infinite Galois extension, since the orbit of $\alpha$ is finite. `argument_val` identifies the image of the argument in $K$ with the expression there. In particular the argument is nonzero in $F_\alpha$.

`product` indexes these terms by $\Gamma\backslash R$ and uses a representative of each orbit. Its `deltaII` equals the product computed using any other representatives. The four branches are the cases of [ChiOrbit](ChiOrbit.md), with $z+1$ in (4.3.4). For roots of type $R_2$ this combines the contributions involving the root and its double, as in KS (1.3.10) and Lemma 4.3.A.

## Changing the characters

For any selector $P$ of one Galois orbit per pair $\{O,-O\}$ and any lifts $t_O$ in the sense of `IsOrbitLift`, `multiplier` computes

$$
 \frac{\Delta_{II}(\chi')}{\Delta_{II}(\chi)}=
 \prod_{O\in P}\left(\frac{\chi'_{\alpha_O}(t_O)}{\chi_{\alpha_O}(t_O)}\right)^{e_{\alpha_O}},
 \qquad \alpha_O=\operatorname{rep}(O).
$$

Here $e_\alpha$ is `normExponent`. Fixed points of negation contribute once. Each other selected orbit accounts for both opposite orbits. This formula describes the second term alone. The inputs do not include a construction of restricted roots, types or norm values from a reductive group.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16 including (1.3.10), §4.3 pp. 35–37 including Lemma 4.3.A, and §4.6 pp. 47–49 for the signed orbit indexing of the change of χ-data.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.2 and 2.5 for a-data and χ-data on the root fields.
