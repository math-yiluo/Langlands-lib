# The discriminant in twisted Jordan descent

`JordanDiscriminantStatement` compares the group and Lie discriminants in
Waldspurger, *Lemme fondamental pondéré tordu*, §4.4, pp. 144–146,
especially the calculation between (2) and (3) and its use in (4)
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

Let $F$ be a nonarchimedean local field of characteristic zero with residue
characteristic $p$. Write $i:D\to G$ for a closed subgroup inclusion of
connected reductive groups. Both Lie algebras are the actual kernels of
reduction over the dual numbers. Write $\sigma,\tau$ for two commuting
linear automorphisms of $\mathfrak g(F)$. Suppose

* $\sigma$ has finite order prime to $p$, and its fixed space is the image
  of $di$,
* $u\in D(F)$ is topologically unipotent, $X\in\mathfrak d(F)$ has
  exponential $u$ in the sense of `IsLieExponential`, and
* $\tau=\operatorname{Ad}(i(u))\sigma$.

The twisted application takes $D=G_\eta$, $\sigma=\operatorname{Ad}(\eta)$
and $\tau=\operatorname{Ad}(\delta)$ for $\delta=i(u)\eta$. The statement
uses the resulting actions and fixed tangent space as inputs. It does not
assert the existence of the decomposition or of the centralizer model.

Then $\ker(1-\tau)=di(\ker(\operatorname{ad} X))$. The residue-normalized
absolute values of `twistedDiscriminant F τ` and `lieDiscriminant F X` agree,
as do `twistedDiscriminantFactor F τ` and `lieDiscriminantFactor F X`.
The determinants are taken on the respective quotients by the kernels.
This formulation also allows a zero determinant.

The exponent $1/2$ printed only on the right of the comparison on p. 145 is
inconsistent with the immediately preceding equality of valuations. The
formulas (2) and (4) take square roots on both sides of the comparison.
The statement expresses both the underlying absolute value equality and
its square root. The author's *Errata*, 3 November 2009, §1, p. 1
(`waldspurger-2009-errata-pondere-tordu`, SHA-256
`a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`),
concerns a different coefficient on pp. 140 and 171–172.
