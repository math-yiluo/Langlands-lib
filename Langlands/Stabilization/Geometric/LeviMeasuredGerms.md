# Singular evaluation on the full measured Levi quotients

Arthur, *A stable trace formula III*, §3, pp. 39–40, (3.10)–(3.12′),
uses products of local distribution values with one exceptional factor.
This module gives the germ interpretation of those products on the
unrestricted product of the local groups. It uses the notion of geometric
distribution in `Endoscopy.Weighted.OrbitalGerm`.

Let $O_i$ be local tests and $L_i$ filters on their regular indices.
Choose a coordinate $j_i$ of each linear map $N_i$ out of the orbital
quotient, and suppose that $x_i\mapsto N_i(x_i)(j_i)$ annihilates the
classes whose regular values vanish eventually along $L_i$. By
`GermTensor.geometric`, `measured` is a linear functional on germs along
the product filter with
$$
 \left[\lambda\longmapsto\prod_i O_i(\lambda_i,x_i)\right]
 \longmapsto \prod_i N_i(x_i)(j_i).
$$
Here $O_i(\lambda_i,x_i)$ denotes evaluation of the orbital class.
`onQuotient` pulls any such functional back along the regular values of
a test quotient and proves membership in the annihilator of vanishing
classes.

`measured_span` inserts the exceptional factor into the tuple of ordinary
ones. Induction on the resulting span identifies the value with the
coordinate $j$ of `distributionProduct`. The extensions used to define
the two sides therefore give the same answer on this span. Applying the
span bounds and distribution identities for `ProductEvaluation` yields
`measured_epsilon` and `measured_unstable`. The latter uses the tensor
formula for transfer and the vanishing of the ordinary local maps on the
transfer kernels. The exceptional map in this case only acts on the
local intersection with the kernel.

For `LeviMeasuredPlaces`, `fullGerm` and `rowGerm` are geometric
distributions on the quotients formed using actual product orbital
measures and, respectively, finite rows of these integrals. Their values
on `fullClass` and `rowClass` agree with `distributionProduct` on the
whole space of representatives under the splitting and central
hypotheses of those maps. This follows by induction on representatives
and the measured regular value formulas. The choices of filters, local
geometric coordinates and rows are inputs. The construction asserts
neither uniqueness on arbitrary germs nor identification with a
specified basis on the central height domain.
