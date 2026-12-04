# The rank-one big cell in a cover of GL_r

The module `Langlands.Covering.KazhdanPatterson.KPRankOneCell` describes the big
Bruhat cell of a root \((i,j)\), \(i<j\), in a central cover
\(\widetilde G\) of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) with \(n\ne0\) in \(F\).
It also computes how the cell factorization depends on the cocycle. Write
\(s(g)=(1,g)\) for the normalized section and \(T\) for the diagonal torus.

## Matrix facts

- `transvectionUnit_mem_upperUnipotent` and `upperTransvectionHom`: for
  \(i<j\), the elementary matrices \(1+xE_{ij}\) form a homomorphism from the
  additive group of \(F\) into the upper unipotent group.
- `diagonalUnits_mul_transvectionUnit_mul_inv`:
  \(\operatorname{diag}(d)(1+aE_{ij})\operatorname{diag}(d)^{-1}=1+(d_i/d_j)aE_{ij}\).
- `transvection_cell_eq`: for \(x\ne0\),
  \(u(1/x)\,W\,u(x)\,\bar u(-1/x)=\operatorname{diag}(1/x\text{ at }i,\ x\text{ at }j)\),
  where \(u(a)=1+aE_{ij}\), \(\bar u(a)=1+aE_{ji}\) and
  \(W=u(-1)\bar u(1)u(-1)\). This follows from
  `GeneralLinear.transvection_lower_mul_upper` with \(c=1\), \(b=x-1\).

## Lifts to the cover

- `kpRootLift` is the canonical lift \(u(x)\) of \(1+xE_{ij}\): the restriction
  of `kpUpperUnipotentLift`, the unique homomorphic lift of the upper
  unipotent group. `projection_kpRootLift` records its projection.
- `conj_kpRootLift_diagonal`: if \(t\) lies over \(\operatorname{diag}(d)\), then
  \(t\,u(a)\,t^{-1}=u((d_i/d_j)a)\). This is `conj_glUpperUnipotentSplitting`
  together with the matrix conjugation above.
- `kpLowerRootLift` is \(\bar u(y)=g\,u(y)\,g^{-1}\) for the chosen lift \(g\)
  (`kpPermutationLift`) of the transposition of \(i\) and \(j\). It lies over
  \(1+yE_{ji}\) (`projection_kpLowerRootLift`).
  `conj_kpLowerRootLift_diagonal` gives \(t\,\bar u(a)\,t^{-1}=\bar u((d_j/d_i)a)\).
- `kpRankOneWeyl` is \(w=u(-1)\,\bar u(1)\,u(-1)\). `projection_kpRankOneWeyl`
  identifies its projection with the permutation matrix of the transposition
  times the diagonal matrix with \(-1\) at \(j\).
- `kpRankOneTorusFactor` is \(h(x)=u(x^{-1})\,w\,u(x)\,\bar u(x^{-1})^{-1}\),
  where Lean's inverse satisfies \(0^{-1}=0\).
  `kpRankOneWeyl_mul_kpRootLift` is the big cell factorization
  \[
   w\,u(x)=u(-x^{-1})\,h(x)\,\bar u(x^{-1}),
  \]
  which holds for every \(x\in F\). At \(x=0\) it reduces to \(h(0)=w\), whose
  projection exchanges \(i\) and \(j\), so \(h(0)\) is not in the covered torus.
  For \(x\ne0\), `projection_kpRankOneTorusFactor` shows that \(h(x)\) lies over
  \(\operatorname{diag}(1/x\text{ at }i,\ x\text{ at }j)\), the value at
  \(x^{-1}\) of `kpRootDiagonal i j`.
- `kpRankOneCoefficient` is the coefficient \(\zeta(x)\in\mu_n(F)\) of \(h(x)\).
  By `kpRankOneTorusFactor_eq`, for \(x\ne0\),
  \(h(x)=\zeta(x)\,s(\operatorname{diag}(1/x\text{ at }i,\ x\text{ at }j))\).
- `mem_leviPreimage_singletons_of_projection_eq`: an element over a diagonal
  matrix lies in the covered torus.

## Invariance of the coefficient

Assume the Kazhdan–Patterson torus law
\(\sigma(\operatorname{diag}(t),\operatorname{diag}(u))=\operatorname{torusPairing}(H,c)(t,u)\)
with coefficients of exponent \(n\).

- `kpRankOneWeyl_inv_conj_kpTorusPowerSection`:
  \(w^{-1}\,s(\operatorname{diag}(t)^n)\,w=s(\operatorname{diag}(t\circ(i\,j))^n)\)
  exactly. The element \(w\) is a lift of the transposition times the lift
  \(d\) of \(\operatorname{diag}(-1\text{ at }j)\). The transposition acts by
  `centerCongr_torusPermutationConj_kpTorusPowerSection` (module
  `KPWeylStabilizer`), and \(d\) commutes with the central section.
- `kpRankOneCoefficient_mul_inv_pow`: for units \(x,\eta\),
  \[
   \zeta(x/\eta^n)=\zeta(x).
  \]
  For an index \(k\) let \(D_k(\eta)\) be the diagonal matrix with \(\eta\) at
  \(k\) and \(1\) elsewhere. Let \(T=s(D_i(\eta)^n)\), which is central in the
  covered torus, and \(b=\eta^n\). Conjugating the four factors of \(h(x)\) by
  \(T\) gives \(T\,h(x)\,T^{-1}=h(x/b)\,M\) with
  \(M=w^{-1}TwT^{-1}=s\big((D_j(\eta)D_i(\eta)^{-1})^n\big)\); the projection of
  \(M\) has entries \(\eta^{-n}\) at \(i\), \(\eta^{n}\) at \(j\) and \(1\)
  elsewhere. Since \(h(x)\) lies in the covered torus, \(T\,h(x)\,T^{-1}=h(x)\).
  Expanding \(s(\cdot)s(\cdot)\) with the torus law, the cocycle factor
  \(\operatorname{torusPairing}(\cdot,t^n)=\operatorname{torusPairing}(\cdot,t)^n\)
  is \(1\), and comparing coefficients gives the claim.

Consequently \(\zeta\) is constant on each coset of the subgroup
\(F^{\times n}\) of \(n\)-th powers in \(F^\times\). The module proves only this
invariance of the coefficient; it makes no statement about traces of
representations of the covered torus.

## Provenance

The canonical lifts of unipotent elements and the cover conventions are those
of Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed pp. 41–43, and of
Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*, §2. The cell
factorization and the invariance of its coefficient are derived here from the
uniqueness of the unipotent lifts, the torus law and the Weyl conjugation
formula of `KPWeylStabilizer`. The coefficient \(\zeta\) is defined relative to
the given normalized section of the given cover; its explicit value is not
computed.
