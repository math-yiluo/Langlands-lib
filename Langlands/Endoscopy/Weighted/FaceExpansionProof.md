# Proof of the separation of signed heights by faces

`Langlands.Endoscopy.Weighted.ChamberWeight.faceExpansion` proves
[`FaceExpansionStatement`](FaceExpansion.md). This is the Euclidean separation
formula for an additive change of heights, after Arthur, *The local behaviour
of weighted orbital integrals*, §6, (6.1)–(6.2), and Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5. The proof
integrates the first variation formula
[`WeightVariationStatement`](WeightVariation.md) once, by induction on the
relative rank. `faceExpansion` applies `faceExpansion_of_weightVariation` to
the theorem `weightVariation` of the module
`Langlands.Endoscopy.Weighted.WeightVariationProof`.

Notation: \(R\) is a root set in a finite-dimensional real inner product space
\(E\) and \(a\) a Levi space. For a face \(Q\), \(R_Q\) is `leviRoots R Q`,
\(d_Q\) is `faceDegree R a Q`, and \(w_R\) is `twistedWeight`. `onFace R a H Q`
is \(w_{R_Q}(S\mapsto H_{Q\cup S})\). A ray is a face with \(d_B=1\)
(`rayFaces`).

## Projected values

`faceValues` proves `FaceValuesStatement`. Let \(Q\) be a face. When some
chamber contains \(Q\), fix one, \(P_0\), and put \(k_Q=\pi_Q(K_{P_0})\), where
\(\pi_Q\) is the orthogonal projection onto the face space of \(Q\); otherwise
put \(k_Q=0\). Write \(K=U-V\) with \(-U\) and \(-V\) positive orthogonal sets. For every
chamber \(P\supseteq Q\), `WeightProjection.sub_mem_faceOrthogonal` puts both
\((-U)_{P_0}-(-U)_P\) and \((-V)_{P_0}-(-V)_P\) in the orthogonal complement of
the face space. So does \(K_{P_0}-K_P\), the difference of the second and the
first. Hence \(\pi_Q(K_P)=k_Q\).

## Facts about faces

The section `Faces` collects what the induction uses.

- `Weighted.empty_mem_faces` in `HeightSplitting`, `faceDegree_empty`, `onFace_empty`: the empty face has
  degree \(0\), and its term is \(w_R(H)\).
- `exists_parabolics_superset_of_face` in `IwasawaChangeProof`: every face lies in a chamber.
- `finrank_relativeSpace_mono`: fewer roots give a smaller relative space.
- `faceDegree_union`: for a ray \(B\) and a face \(T\) of \(R_B\),
  \(d_{B\cup T}=d^{R_B}_T+1\). This uses `HeightBlock.leviRoots_union`.
- `onFace_union`: the term of \(R_B\) at \(T\) is the term of \(R\) at
  \(B\cup T\).
- `SignedHeight.face` and `ProjectsOnFaces.face`: restricted to the chambers
  containing a face \(B\), a signed height \(H\) gives the signed height
  \(S\mapsto H_{B\cup S}\) of \(R_B\). Projected values \(k\) likewise give
  \(T\mapsto k_{B\cup T}\). The second uses `HeightBlock.faceSpace_union`, by
  which the face space of \(T\) for \(R_B\) is the face space of \(B\cup T\).
- `unitRay_mem_faceSpace` and `inner_unitRay_eq`: the unit vector \(N_B\) of a
  ray lies in the face space of \(B\). By `faceSpace_mono`, the face space of
  \(B\) is contained in the face space of \(B\cup T\), so \(N_B\) lies in both.
  Choose a chamber \(P\supseteq B\cup T\). Then \(k_B=\pi_B(K_P)\) and
  \(k_{B\cup T}=\pi_{B\cup T}(K_P)\); since both projections are self-adjoint
  and fix \(N_B\), both pairings equal \(\langle N_B,K_P\rangle\). Hence
  \(\langle N_B,k_B\rangle=\langle N_B,k_{B\cup T}\rangle\).

## The coefficients

Let \(N\) be unit ray vectors, and for each ray \(B\) let \(c^B\) be separating
coefficients for \(R_B\). `rayCoeff R a N cB` is

$$
 c_Q(x)=[Q=\varnothing]+\frac1{d_Q}\sum_{B\ \text{ray}}\
 \sum_{\substack{T\in\mathrm{faces}(R_B,a)\\ B\cup T=Q}}
 -\langle N_B,x\rangle\,c^B_T(x).
$$

The second term is \(0\) when \(d_Q=0\), because Lean sets \(0^{-1}=0\).
`faceDegree_mul_rayCoeff` computes \(d_Q\,c_Q(x)\): it is the double sum,
also when \(d_Q=0\). In that case the sum is empty, by `faceDegree_union`.
`continuous_rayCoeff` and `rayCoeff_empty` give continuity and
\(c_\varnothing=1\).

## The derivative

`neg_sum_rays_eq` rewrites the right side of the first variation formula. Fix
signed heights \(H,K\) with projected values \(k\), and \(s\in\mathbb R\). The
separating property of \(c^B\), applied to the restricted data at the ray
\(B\), gives

$$
 \mathrm{onFace}(H+sK,B)=\sum_{T}s^{d^{R_B}_T}\,c^B_T(k_{B\cup T})\,
 \mathrm{onFace}(H,B\cup T).
$$

Replace \(\langle N_B,k_B\rangle\) by \(\langle N_B,k_{B\cup T}\rangle\) and
\(d^{R_B}_T\) by \(d_{B\cup T}-1\). Then regroup the pairs \((B,T)\) by
\(Q=B\cup T\), which is a face by `HeightBlock.union_mem_faces`
(`Finset.sum_fiberwise_of_maps_to`). With `faceDegree_mul_rayCoeff` this gives

$$
 -\sum_{B\ \text{ray}}\langle N_B,k_B\rangle\,\mathrm{onFace}(H+sK,B)
 =\sum_{Q}d_Q\,s^{d_Q-1}\,c_Q(k_Q)\,\mathrm{onFace}(H,Q).
$$

## The induction step

`separateHeights_rayCoeff` assumes `FirstVariationStatement` and proves that
`rayCoeff R a N cB` separates heights for \(R\). Put

$$
 F(s)=\sum_Q s^{d_Q}c_Q(k_Q)\,\mathrm{onFace}(H,Q),\qquad G(s)=w_R(H+sK).
$$

Termwise differentiation gives \(F'(s)\). The first variation formula,
rewritten by `neg_sum_rays_eq`, gives the same expression for \(G'(s)\). So
\(F-G\) has derivative \(0\) on \(\mathbb R\), and it is constant
(`is_const_of_deriv_eq_zero`). At \(s=0\), only the empty face contributes
to \(F\): a face \(Q\ne\varnothing\) has either \(d_Q>0\), so \(0^{d_Q}=0\),
or \(d_Q=0\), so \(c_Q=0\). Hence \(F(0)=w_R(H)=G(0)\), and \(F(t)=G(t)\) for
every \(t\).

## Induction on the relative rank

`exists_separateHeights` assumes `WeightVariationStatement` and inducts
strongly on \(\dim\) `relativeSpace R a`, for all root sets \(R\) at once. The
first clause of `WeightVariationStatement` gives unit ray vectors \(N\). For a
ray \(B\), \(R_B\) is a root set (`isRootSet_leviRoots`) and \(a\) is a Levi
space for it (`isLeviSpace_leviRoots_of_mem_faces`). Its relative rank is one
less, so the induction hypothesis gives separating coefficients \(c^B\). The
proof chooses them for all rays at once and applies
`separateHeights_rayCoeff`. `faceExpansion_of_weightVariation` combines this
with `faceValues`.
