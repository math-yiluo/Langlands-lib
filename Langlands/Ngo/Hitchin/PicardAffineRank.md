# Affine rank of the unframed Picard group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §§4.8.2–4.9.3, pp. 68–70, compares two different kernels. The stack kernel of extension along $j:J\to K$ remembers a trivialization of the extended torsor. Its dimension is the global defect. Chevalley's theorem concerns the identity component of a smooth commutative **group**. One must pass from torsors to the sheaf of classes and compare the kernels before interpreting the defect as an affine rank.

## The group and its rank

`UnframedPicardRepresentation X J` gives a smooth commutative group over the field and a map from the presheaf `picardIsoClasses X J` to its functor of points. Local injectivity and local surjectivity for the big fppf topology specify the sheafification, since the target is a representable fppf sheaf. The multiplication must classify contracted products on every test scheme. The point of a family uses the equivalence between the groupoid of bundles and the fibre of `bunStack`.

`HasPicardAffineRank X J d` asks for such a presentation with `HasChevalleyRanks` equal to $(a,d)$ for some $a$. In particular, the smooth connected affine kernel of a surjection of the identity component onto an abelian variety has dimension $d$. No trivialization at a marked point enters this definition. A framed presentation may have a larger affine rank.

## A geometric criterion

`PicardAffineRankComparisonStatement` is a derived, conditional form of the dimension argument of §4.9.3. Over an algebraically closed field take unframed presentations $P,Q$ for $J,K$, and a `PicardKernelRepresentation` $R$ for the stack kernel. `PicardKernelComparison` requires the following data and hypotheses.

* A homomorphism $f:P\to Q$ classifies extension along $j$, as tested by equivariant maps of torsors in families.
* The neutral component of $Q$ is proper. The ordinary scheme kernel $L=\ker f$ is affine and smooth of some fixed relative dimension. It need not be connected.
* There is an étale homomorphism $R\to L$ whose composite into $P$ classifies the underlying torsor of every reduction. No dimension is prescribed for $R$ or for the connected affine part of $P$.

The assertion is that `HasGlobalDefect X j d` holds exactly when the specified $P$ has affine rank $d$. The reason to expect the criterion is that every smooth connected affine subgroup maps trivially into a proper group. Applying this in both directions identifies the affine part of $P^0$ with $L^0$. Removing a trivialization by an étale map preserves the dimension here.

In Ngô's application $J$ is the specialized twisted regular centralizer and $K=J_a^\flat$ is its Néron model. The affine-rank interpretation uses the finite unramified fixed torus hypothesis of Lemma 4.8.4. That hypothesis controls the stabilizers relevant to removing the trivialization. The criterion assumes the indicated geometric properties explicitly. It does not construct the presentations, establish those properties from the fixed torus hypothesis, or assert the interpretation for arbitrary Hitchin parameters.
