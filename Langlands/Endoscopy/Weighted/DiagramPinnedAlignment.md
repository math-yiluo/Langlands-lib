# The correcting element in the Levi of a diagram

`Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentStatement` concerns
two connected reductive groups \(D,E\) with split pinnings over an
algebraically closed field \(K\) of characteristic zero. For each
isomorphism \(\psi:D\to E\) one can choose \(x\in D(K)\) so that
\(\psi\circ\operatorname{Int}(x)\) underlies an isomorphism of the
pinnings, including the simple root vectors. The underlying pinned
group isomorphism is unique among all such corrections. The choice of
\(x\) can vary by a central point.

Suppose \(\nu,\nu'\) are cocharacters of the two pinning tori,
dominant for the respective bases, and \(\psi\) takes \(\nu\) to
\(\nu'\) in the groups. Then \(x\) centralizes the image of \(\nu\),
and the torus isomorphism of the corrected map still carries
\(\nu\) to \(\nu'\).

This is the geometric step in Waldspurger's weighted twisted fundamental
lemma, §5.4, p. 153, for the map \(\bar\psi[y]\). The cocharacters
define the parabolic and Levi of §5.2, p. 148. Their dominance expresses
the two Borel inclusions. Indeed, after aligning the pinnings, the
transported cocharacter and \(\nu'\) are conjugate dominant
cocharacters in a common torus and hence coincide. Thus the correction
belongs to the source Levi even when the cocharacter lies on several walls.
