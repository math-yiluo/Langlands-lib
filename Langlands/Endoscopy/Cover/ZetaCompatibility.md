# The ordinary parameter for ζ-data

`CoverDatum.zetaCompatibility` proves the normalization `ZetaCompatibility` in the setting of `GenuineCorrespondence`. The formula comes from Kaletha, *On L-embeddings and double covers of tori over local fields* (2026), §3.4, Lemma 3.4.4, pp. 1244–1246. The proof uses the given Artin family, surjectivity of the finite Weil projection, and the ordinary induction normalization `IsInductionCompatible`. It allows any of the representatives in `WeilChoice` and keeps the orbit indices even for repeated labels.

## The parameter on a pair stabilizer

Fix a representative $a$. Write $H=W_a$ and $P=W_{\pm a}$, and write $d(u)=\zeta_a(\operatorname{Art}_a(u))$ on $H$. With $v_0\in H$ and $v_0,v_1$ the specified right transversal in $P$, let $r(x)$ represent $Hx$ and put

$$c(u)=d\big(v_0 u r(v_0 u)^{-1}\big),\qquad u\in P.$$

This is `localZeta`. For $x\in H$, left multiplication by $v_0 x v_0^{-1}$ does not change the representative, so multiplicativity and Artin conjugacy give $c(xu)=d(x)c(u)$. On $H$ the representative is $v_0$, so $c=d$. The stabilizer $H$ is open because the finite Galois automorphism group is discrete. Near $u$ one has $c(y)=d(yu^{-1})c(u)$, proving continuity on $P$ from continuity of $d$ on $H$.

For $u\in P\setminus H$ and $v\in H$, conjugation of $v$ by $u$ inverts $d(v)$ by equivariance and the opposite-index rule for ζ-data. This gives $c(uv)=c(u)c(v)^{-1}$. When both $u,v$ interchange the two indices, $uv^{-1}$ and $v^2$ belong to $H$. The transfer condition places the Artin value of $v^2$ in the pair field, where ζ-data are trivial. Applying the left multiplication formula to $u=(uv^{-1})v$ and $uv=(uv^{-1})v^2$ gives the same inverse rule. These cases prove `IsPairParameter`.

## Passing to all orbits

`IsInductionCompatible` applied to $c$ and the continuous character on the field units supplies one ordinary cocycle per representative. Its character on the torus evaluates the given ζ-datum on a lift of the orbit coordinate. The product of these cocycles has the prescribed parameter because evaluation and the dual character identification preserve finite products.

To compute the character of the product, the proof matches the Weil representatives bijectively to the signed quotient orbits using surjectivity of the Weil projection and uniqueness in `WeilChoice.orbit`. The quotient representative used in `orbitProduct` can differ from the Weil representative. `moved_coordinate` transports a lift along a Galois element when the two indices are conjugate. The symmetric orbit map is compatible with this transport because any two elements interchanging the pair agree on the field units. If only the opposite index is conjugate, both indices are asymmetric. The orbit maps are then identities, and inversion of the torus coordinate cancels inversion of the ζ-character. Thus each factor equals the corresponding factor of `orbitProduct`, proving `HasZetaCharacter`.
