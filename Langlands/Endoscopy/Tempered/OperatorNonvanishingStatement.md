# Detecting an operator sum with a Whittaker line

`Langlands.Endoscopy.Tempered.OperatorNonvanishingStatement` isolates a local input for extracting one scalar from a product identity. Let $G$ be a Hausdorff locally compact totally disconnected group with Borel Haar measure $\mu$, $U$ a subgroup and $\chi$ a character of $U$. For a finite family of admissible representations $R_b$ with equivariant endomorphisms $T_b$, write

$$A(f)=\sum_b\operatorname{tr}(R_b(f\,d\mu)T_b).$$

Suppose each $R_b$ is given with a finite splitting into irreducible admissible representations. Assume that $\operatorname{Hom}_U(R_{b_0},\chi)$ has dimension one, that all the other such spaces vanish, and that $T_{b_0}$ is surjective. The assertion gives a Schwartz–Bruhat function $f$ with $A(f)\ne 0$. At $f$ the character of **each occurrence** in the splittings has value one if the occurrence admits a nonzero $(U,\chi)$-functional, and zero otherwise. For every functional $\Omega$ in the line one has

$$\Omega\circ T_{b_0}=A(f)\Omega.$$

This is a derived statement. Pullback on the line gives a nonzero eigenvalue by surjectivity. Dividing the whole family by this eigenvalue lets one use `FixesGenericOfWhittakerStatement` and `GenericCoefficientStatement` to recover it as a character sum. The eigenvalue of the original operator is unrestricted.

## Use in the comparison

For normalized induction from the Weyl-fixed classes, the operator includes the extension pairing. Finite splitting, the Whittaker dimensions and surjectivity on the specified induction must be proved in the application. Arthur (6.4.4) and Mok (7.4.9) place the constant on the transferred side. A nonzero value of $A$ at the distinguished place allows one to invert that constant once the comparison holds there and a transfer exists for the detecting test. The same nonvanishing also permits a choice of auxiliary tests with a nonzero product. The statement concerns the group on which the inductions are defined. An outer average and component indices need a separate comparison for the even orthogonal case.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§D.2 and D.4, pp. 181–182 and 188–189, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
