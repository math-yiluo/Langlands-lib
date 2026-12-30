# The Picard kernel and affine rank on the pointed Kostant chart

`KostantPointedDefectStatement` relates the number labelling a pointed normalization stratum to the regular centralizer of the corresponding Hitchin parameter. It combines the local dimensions in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§3.7.5–3.8.3, pp. 47–49, the Picard kernel and rank comparison in §§4.8.2–4.9.5, pp. 68–70, and the strata of Lemma 5.6.1 and §§5.6.5–5.6.6, pp. 100–101. The tangent criterion and the framing shift are additional comparisons used to apply the rank formula.

## The chart

Start with a smooth proper geometrically connected curve over a field, a line bundle $D$, a pinned split group in good characteristic, an identification with the reduced root datum, and a finite étale torsor action preserving the pinning base. The conclusion supplies a splitting cover, the twisted Kostant pair and its centralizer, the regular cameral evaluation satisfying the root condition, and a quasi-compact locally finite type scheme representing sections of the twisted base. The $D$-twisted centralizer is smooth and affine.

Take a projective pullback curve over an algebraically closed field as in the statement. The comparison gives the pullback of regular bases, a universal cameral normalization, and existence of pointed normalization strata and lifts of the marking to the splitting cover. For any such stratification a numerical label recovers the defect at the image of each scheme point in the original regular base. For every lift the monodromy labelling is unique.

## The fibre and the local factors

At a geometric point over $\Omega$, write $n$ for the stratum value. The projected lift gives a regular mark and a marked split component. For this component, adapted frames and a cocharacter basis give the map $j$ to the fixed group on the normalization. The number $n$ equals both `cameralDelta` at the original parameter and `globalDefect` for $j$. The stack kernel, which remembers a trivialization of the extended torsor, has a smooth representative isomorphic to the product of the local kernels $Q_i$.

The finite set $T$ consists of the $\Omega$-points of the curve outside the regular open. These are exactly the points where the order $d_i$ of the full root discriminant is positive. The conductor $c_i$ is the rank drop of `IsArcConductor`. For every point the invariant Lie defect $\delta_i$ satisfies $2\delta_i+c_i=d_i$. On $T$ the dimension of $Q_i$ equals $\delta_i$. The product has dimension $n$, and

$$
n=\sum_{i\in T}\delta_i,\qquad
2n=\sum_{i\in T}(d_i-c_i)=\#\Phi\,\deg D-\sum_{i\in T}c_i .
$$

Here $\Phi$ indexes all roots. The final equality uses integer arithmetic. These conclusions apply before imposing the fixed subgroup condition of §4.8.4.

## Passing to affine rank

The second subgroup of the monodromy pair acts on the cocharacter lattice. Vanishing of its invariant cocharacters implies finiteness of the fixed subgroup of the torus. Formal unramifiedness is equivalent to vanishing of the fixed vectors of the cocharacter matrices over $\Omega$. Under the integral vanishing hypothesis, invertibility of the subgroup order in $\Omega$ suffices for formal unramifiedness.

Suppose the fixed subgroup is finite and formally unramified. For any regular mark and any unframed and rigidified models, `ComponentFrame.RegularFrameModels` supplies the framing projection. Its rank comparison preserves the abelian rank and adds $r=\operatorname{rank}_{\mathbb Z} M$ to the affine rank, where $M$ is the character lattice. `UnframedPicardPremise` gives both models from the section bound. This premise concerns representability of the sheaf of isomorphism classes.

With that premise and `NeutralNormPropernessPremise`, which gives properness of the neutral Picard group in the normalized comparison, `ComponentFrame.RegularFrameLevel` identifies $n=d$ with `HasPicardAffineRank` at $d$ for every $d$. At each regular mark it gives a rigidified model whose affine rank is $r+d$ exactly when $n=d$. Both ranks use Chevalley decompositions of identity components. The two general geometric premises remain hypotheses.
