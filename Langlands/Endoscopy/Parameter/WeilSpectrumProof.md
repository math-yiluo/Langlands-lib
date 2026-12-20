# Proof of the Weil spectrum statement

The theorem `Langlands.Endoscopy.Parameter.WeilSpectrumProof.weilSpectrumStatement_holds` proves `WeilSpectrumStatement` of the module `WeilSpectrum`, in every pair of universes `u`, `v`. Let $\sigma$ and $\rho$ be L-parameters of $W_E$ that are trivial on the Deligne $\mathrm{SL}_2$, bounded on the Weil group (`TemperedL`), and conjugate-self-dual (`IsConjugateSelfDual`) for the conjugation data of the statement. Let $Z$ be `weilSpectrum` of ${}^c\sigma\otimes\rho$. Then every $z\in Z$ has $|z|=1$ and $Z^{-1}=Z$ with multiplicities. If $\sigma$ and $\rho$ are irreducible, $1$ occurs in $Z$ once when $\sigma\cong\rho$ and not at all otherwise.

This is the input to §7.3 (p. 128) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`), as described in `WeilSpectrum.md`. The Lean proof follows the outline given there. Unitarity gives unit eigenvalues and a semisimple Frobenius. Conjugate self-duality, through a Riesz map, makes multiplicities symmetric under complex conjugation, which is inversion on the unit circle. The eigenvalue-$1$ space is identified with intertwining matrices, and Schur's lemma counts them.

Throughout, $\Phi$ is `parameterFrobenius F E`, $I$ is `inertia F E`, and `geometricPair F E τ` is the Weil–Deligne pair of a parameter $\tau$. By definition (`BlockGamma`, `CommonClosurePair`), `weilSpectrum F E τ` is the multiset of roots of the characteristic polynomial of `kernelOperator (artinFactorPair F E τ) I Φ`, and `artinFactorPair F E τ` is the dual of `geometricPair F E τ`. The operator `kernelOperator B I g` is the action of $g$ on the $I$-invariants of the kernel of the monodromy of $B$.

## Operators preserving a Hermitian form

Let $T$ be an endomorphism of a finite-dimensional complex space $U$ that preserves a positive definite Hermitian form $h$ (an `InnerProductSpace.Core`).

- `norm_eq_one_of_hasEigenvalue`: every eigenvalue $z$ of $T$ has $|z|=1$. For an eigenvector $v$, $h(v,v)=h(Tv,Tv)=|z|^2h(v,v)$ and $h(v,v)\ne0$.
- `isSemisimple_of_preserves`: $T$ is semisimple. $T$ is injective by definiteness, so it maps each invariant subspace $p$ onto itself. Then the orthogonal complement $p^\perp$, for the inner product space built from $h$, is invariant and complementary to $p$.
- `count_roots_charpoly`: for semisimple $T$, the multiplicity of $z$ as a root of the characteristic polynomial is $\dim\ker(T-z)$. The multiplicity is the dimension of the maximal generalized eigenspace (`LinearMap.finrank_maxGenEigenspace_eq`), which equals the eigenspace for a semisimple operator.
- `exists_core_of_isCompact`: a homomorphism $r:W\to\mathrm{GL}_N(\mathbb C)$ whose image has compact closure preserves a positive definite Hermitian form on `ULift (Fin N → ℂ)`, acting through `wdCoordinates`. The closure $K$ of the image is a compact subgroup. `Langlands.RealReductive.exists_unitary_hilbertRepresentation_of_compact` gives an injective linear map $e$ into a Hilbert space that turns the action of $K$ into unitary operators. The form is $h(x,y)=\langle e\,x,e\,y\rangle$.

## Joint eigenspaces

For a Weil–Deligne representation $B$, a subgroup $I$, an element $g$ and $z\in\mathbb C$, `eig B I g z` is the subspace of vectors killed by the monodromy, fixed by $I$, and multiplied by $z$ under $g$.

- `finrank_eigenspace_kernelOperator`: for normal $I$, the $z$-eigenspace of `kernelOperator B I g` has the dimension of `eig B I g z`. The inclusion of the $I$-invariants of the monodromy kernel into $B$ maps that eigenspace onto `eig B I g z`.
- `map_eig_le`, `finrank_eig_eq_of_equiv`: an isomorphism of Weil–Deligne representations maps `eig` into `eig`, so isomorphic representations have joint eigenspaces of equal dimension.
- `representation_eq_of_coset`: for normal $I$ and an $I$-fixed vector $v$, if $hg^{-1}\in I$ then $h$ and $g$ act alike on $v$.
- `finrank_eig_le_dual`: let $B$ have zero monodromy and carry a positive definite Hermitian form $h$ invariant under the group. Then $\dim$ `eig B I g z` $\le\dim$ `eig B.dual I g` $\bar z$. The Riesz map $J(v)=h(v,\cdot)$ is additive, injective and conjugate-linear, and it intertwines $B$ with the dual action $f\mapsto f\circ B(x^{-1})$. It therefore maps the joint $z$-eigenspace into the joint $\bar z$-eigenspace of the dual. The dual monodromy $-N^{*}$ vanishes because $N=0$. The inequality of dimensions comes from `lift_rank_le_of_surjective_injective` applied with complex conjugation.

## Conjugation and the abstract spectral statement

- `eig_conjugatePair`: let $c$ be an automorphism of the Weil group preserving `normCharacter F E`, and let $\Phi$ be a geometric Frobenius. Then `eig (conjugatePair F E c hc A) I Φ z` has the dimension of `eig A I Φ z`. The pair `conjugatePair` acts through $A\circ c$. Since $c$ preserves the norm character, it preserves inertia (`degree_eq_of_normCharacter_eq`), and $c(\Phi)$ is again a geometric Frobenius. So $c(\Phi)\Phi^{-1}\in I$ (`frobenius_coset`), and `representation_eq_of_coset` shows that both spaces are the same subspace.
- `spectrum_of_conjugateSelfDual`: let $B$ be a pair that is unitary and has zero monodromy, with an isomorphism $B\cong$ `conjugatePair F E c hc B.dual`. Let $Z$ be the root multiset of the characteristic polynomial of $T=$ `kernelOperator B.dual I Φ`. Then every $z\in Z$ has $|z|=1$, $Z^{-1}=Z$, and the multiplicity of $1$ in $Z$ is $\dim$ `eig B I Φ 1`.

  The dual of a unitary representation is unitary (`FiniteRepresentation.isUnitary_dual`), and so is its inertia-kernel representation (`WeilDeligneRepresentation.isUnitary_inertiaKernelRepresentation`). So $T$ preserves a positive definite Hermitian form, is semisimple, and has all its eigenvalues on the unit circle. By `count_roots_charpoly` and `finrank_eigenspace_kernelOperator`, the multiplicity of $z$ in $Z$ is $\dim$ `eig B.dual I Φ z`. The isomorphism and `eig_conjugatePair` show that this equals $\dim$ `eig B I Φ z`. By `finrank_eig_le_dual`, it is at most the multiplicity of $\bar z$. Applying this to $\bar z$ gives equality, so $Z$ is stable under conjugation with multiplicities. On the unit circle $z^{-1}=\bar z$, so $Z^{-1}$ is the image of $Z$ under conjugation, which is $Z$ (`Multiset.count_map_eq_count'`).

## Conjugate self-duality of a tensor product

- `isConjugateSelfDual_congr`: `IsConjugateSelfDual D ρ` depends only on the automorphism `D.c`.
- `isConjugateSelfDual_tensor`: if $X\rho(g)=({}^t\rho(cg)^{-1})X$ and $Y\sigma(g)=({}^t\sigma(cg)^{-1})Y$ for all $g$, then the Kronecker product $X\otimes Y$ (`tensorGL (X, Y)`) does the same for `tensorGL.comp (ρ.prod σ)`. The proof uses the multiplicativity of `tensorMatrix` and the fact that it commutes with transposition.

## Schur's lemma for matrices

For homomorphisms $r:W\to\mathrm{GL}_m(\mathbb C)$ and $s:W\to\mathrm{GL}_n(\mathbb C)$, `matrixRep r` is the representation on column vectors. It is the representation of `matrixObject r`, so the statement's irreducibility hypothesis is `(matrixRep r).IsIrreducible`. `matrixHom r s` is the space of $n\times m$ matrices $P$ with $P\,r(w)=s(w)\,P$ for all $w$.

- `matrixHomEquiv`: `Matrix.toLin'` identifies `matrixHom r s` with the intertwining maps from `matrixRep r` to `matrixRep s`.
- `finrank_matrixHom_of_iso`: if `matrixRep r` is irreducible and some invertible $P$ (with inverse $Q$) intertwines $r$ with $s$, then `matrixHom r s` has dimension $1$. $Q$ intertwines $s$ with $r$, so $X\mapsto PX$ is a linear isomorphism from `matrixHom r r` onto `matrixHom r s`. The endomorphisms of an irreducible representation form a line (`Representation.IsIrreducible.finrank_intertwiningMap_self`).
- `finrank_matrixHom_of_not_iso`: if both are irreducible and no invertible intertwining matrix exists, `matrixHom r s` is zero. A nonzero intertwiner between irreducible representations is bijective (`Representation.IsIrreducible.bijective_or_eq_zero`), and the matrix of its inverse would be an inverse intertwining matrix.

## Fixed vectors of a Kronecker product

- `vecMatrix` is the linear isomorphism from $\mathbb C^{mn}$ to $n\times m$ matrices sending $x$ to the matrix with entries $X_{ba}=x(\text{finProdFinEquiv}(a,b))$.
- `tensorMatrix_mulVec_eq_iff`: $(S\otimes R)\,x=x$ if and only if $R\,X\,{}^tS=X$ for $X=$ `vecMatrix x`. This is `Matrix.kronecker_mulVec_vec`, after undoing the reindexing by `finProdFinEquiv` in `tensorMatrix`.
- `fixed_iff_intertwine`: if $A\,T={}^t(S^{-1})\,A$ for invertible $S,T,A$, then $R\,X\,{}^tS=X$ if and only if $R\,(XA)=(XA)\,T$. Multiply on the right by the invertible matrix ${}^t(S^{-1})A$, whose inverse is $A^{-1}\,{}^tS$.

## The geometric pair of a parameter trivial on the Deligne factor

Let $\tau$ be a parameter with $\tau(1,x)=1$ for all $x\in\mathrm{SL}_2$.

- `geometricPair_monodromy`: the monodromy of `geometricPair F E τ` is zero. Its entries are derivatives at $0$ of $z\mapsto\tau(1,\text{deligneRoot}\,z)_{ij}$, which is constant.
- `geometricPair_representation`: $w$ acts by $\tau(w,1)$, because $\tau(w,\mathrm{diag}(w))=\tau(w,1)\,\tau(1,\mathrm{diag}(w))$.
- `geometricPair_isUnitary`: if $\tau$ is bounded, the pair is unitary, by `exists_core_of_isCompact` for $w\mapsto\tau(w,1)$.
- `weilSpectrum_of_conjugateSelfDual`: let $\tau$ be bounded and conjugate-self-dual for `D.prodTrivial SL₂`, where `D.c` preserves `normCharacter F E`. Then `weilSpectrum F E τ` lies on the unit circle and satisfies $Z^{-1}=Z$. The multiplicity of $1$ in it is $\dim$ `eig (geometricPair F E τ) I Φ 1`. Conjugate self-duality gives an invariant nondegenerate pairing (`conjugateDualityPairing`), hence a `ConjugatePairing` (`invariantPairing_iff`). Its `toGeometricEquiv` is an isomorphism from `geometricPair F E τ` to `conjugatePair F E D.c hc (artinFactorPair F E τ)`, and `spectrum_of_conjugateSelfDual` applies.
- `exists_zpow_mem_inertia`: every $w$ in the Weil group satisfies $w\,\Phi^{-n}\in I$ for some $n\in\mathbb Z$. Transport $w$ by `standaloneWeilEquiv F E` to the Weil group of $E$ viewed as a $p$-adic field. There $\Phi$ corresponds to `localGeometricFrobenius`, whose `localDegree` is $1$ (`localGeometricFrobenius_degree`). Take $n$ to be the degree of $w$. Then $w\,\Phi^{-n}$ has degree $0$, so it lies in `localInertia`, which corresponds to $I$ (`standaloneWeilEquiv_symm_mem_inertia`).
- `representation_eq_self_of_fixed`: a vector fixed by $I$ and by $\Phi$ is fixed by the whole Weil group. Write $w$ as $(w\Phi^{-n})\Phi^n$ and use `representation_eq_of_coset`, with induction on $n\in\mathbb Z$.
- `finrank_eig_one_tensor`: let $\sigma'$ and $\sigma$ have degree $h$ and $\rho$ degree $h'$. Let $A$ be an invertible matrix with $A\,\sigma(w,1)={}^t(\sigma'(w,1)^{-1})\,A$ for all $w$. If $\sigma'\otimes\rho$ is trivial on $\mathrm{SL}_2$, then $\dim$ `eig (geometricPair F E (tensorL σ' ρ)) I Φ 1` equals $\dim$ `matrixHom` of $w\mapsto\sigma(w,1)$ and $w\mapsto\rho(w,1)$. The monodromy is zero, so by `representation_eq_self_of_fixed` the space `eig … 1` consists of the vectors fixed by every $\tau(w,1)=\sigma'(w,1)\otimes\rho(w,1)$. The linear isomorphism $v\mapsto$ `vecMatrix v` $\cdot A$ maps it onto `matrixHom`, by `tensorMatrix_mulVec_eq_iff` and `fixed_iff_intertwine`.
- `weilSpectrum_tensor`: let $\sigma'$ and $\rho$ be bounded, trivial on $\mathrm{SL}_2$, and conjugate-self-dual for `D.prodTrivial SL₂` with `D.c` norm-preserving, and let $A$ be as above. Then `weilSpectrum F E (tensorL σ' ρ)` lies on the unit circle and satisfies $Z^{-1}=Z$, and the multiplicity of $1$ in it is $\dim$ `matrixHom`. The tensor product is trivial on $\mathrm{SL}_2$, is bounded (`tensorL_tempered`), and is conjugate-self-dual (`isConjugateSelfDual_tensor`). So `weilSpectrum_of_conjugateSelfDual` and `finrank_eig_one_tensor` apply.

## Assembly

`weilSpectrumStatement_holds` first records the Schur count. For irreducible `matrixObject` of $w\mapsto\sigma(w,1)$ and $w\mapsto\rho(w,1)$, $\dim$ `matrixHom` is $1$ if an invertible intertwining matrix exists and $0$ otherwise, by `finrank_matrixHom_of_iso` and `finrank_matrixHom_of_not_iso`. It then applies `weilSpectrum_tensor` in each case of `lift`, with $A$ the matrix of conjugate self-duality of $\sigma$.

- No lift: ${}^c\sigma=\sigma$, and `D` is `ConjugationData.untwisted` of the Weil group. Its automorphism is the identity, so the norm condition holds trivially. Both `D.prodTrivial SL₂` and the statement's `ConjugationData.untwisted` of $W_E\times\mathrm{SL}_2$ have the identity as automorphism, and `isConjugateSelfDual_congr` transfers the hypotheses. The relation $A\,\sigma(g)={}^t(\sigma(g)^{-1})\,A$ at $g=(w,1)$ is the required condition on $A$ with $\sigma'=\sigma$.
- A lift `s`: ${}^c\sigma=$ `s.conjugateL σ`, which is $(w,x)\mapsto\sigma(\text{s.action}\,w,x)$, and `D` is `s.weilData`, whose automorphism is `s.action`. The statement's `s.lData` is `s.weilData.prodTrivial SL₂`, and the norm condition is `s.norm_action`. ${}^c\sigma$ is trivial on $\mathrm{SL}_2$ because `s.action` fixes $1$. It is bounded because its values on the Weil group are those of $\sigma$ precomposed with the surjective `s.action`, so both have the same image. It is conjugate-self-dual with the same matrix $A$: evaluate the relation for $\sigma$ at `s.lData.c g`. The relation for $\sigma$ at $(w,1)$ reads $A\,\sigma(w,1)={}^t({}^c\sigma(w,1)^{-1})\,A$, which is the required condition with $\sigma'={}^c\sigma$.
