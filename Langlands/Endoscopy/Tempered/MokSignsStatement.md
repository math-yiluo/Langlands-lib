# The determinant presentation of the unitary summation range

`MokSignsStatement` identifies the weak globalization coordinates of `WeakComponents` with those of `MokComponents` for the unitary groups. This is a coordinate calculation for the component group of Mok (3.4.15) and the ranges of Proposition 7.4.1 and Remark 7.4.2.

## Coordinates

Let $B$ be the signs of a finite family of simple constituents and $A$ a presentation of the projected signs. `B.MokLabels odd tag` requires all of the following.

* There is no special determinant condition.
* The map `tag` enumerates the active coordinates exactly once. These are the orthogonal multiplicity spaces, of positive multiplicity and good parity.
* The bit $B.z(\mathrm{tag}(k))$ of the scalar minus identity is one exactly on the indices marked by `odd`.

For a raw sign vector $a$, `mokSignsOf` is the vector $s(a)_k=(-1)^{a_{\mathrm{tag}(k)}}$ of integral units. Write $\sigma_k=-1$ at the odd coordinates and $1$ elsewhere. The first conclusion gives an equivalence

$$
 \alpha : A.S \simeq (\{\pm1\}^{\kappa})/\langle\sigma\rangle
$$

carrying addition to multiplication and sending every projected $a$ to the class of $s(a)$. This compatibility is `ReadsMok`. The enumeration allows the index set of the orthogonal factors to differ from that of all simple constituents. In particular the connected symplectic factor of (7.4.2) contributes no coordinate. In (7.4.2) and (7.4.3) the weak summation conditions select every component, as needed for (7.4.6).

## Regular range

Take $r$ indices, numbered from zero, with `odd1 q r` marking the indices $k\ge q$. In addition to the label conditions, assume that the constituents of multiplicity two are exactly the images of $k<q$. Then the equivalence can be chosen so that a component satisfies `InSum A .regular` if and only if its image belongs to `ell1 q r`. This is the range of (7.4.5) for case (7.4.1). The coordinate calculation itself uses no lower bounds on $q,r$. The corresponding global identities have their own degree and multiplicity hypotheses.

## Source

* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §3.4 (3.4.15), §§6.2 and 7.4, especially (7.4.1–6), Proposition 7.4.1 and Remark 7.4.2, pp. 201–203, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
