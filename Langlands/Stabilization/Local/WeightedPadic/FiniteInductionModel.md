# A section model for finite-length twisted induction

`TraceImage.Separation.FiniteInductionModel` formulates the section
model needed for finite-length character transfer. For a source Levi
$Q$ in characteristic zero write $i$ for its inclusion, $j$ for its
twisted inclusion, $U$ for its chart radical and $r$ for the positive
chart root. Given a smooth finite-length representation $\pi$ of the
Levi with an endomorphism $A$ satisfying the twisted intertwining law,
the conclusion asks for a smooth admissible finite-length ambient
representation $\tau$ with an endomorphism $B$ satisfying the ambient
intertwining law.

The evaluations $E_x$ of `SectionModel` separate vectors. The action is
right translation, and the functions $f(x)=E_x w$ satisfy `Covariant`,
namely

$$
f(i(m)ux)=\frac{r(m)}{r(1)}\pi(m)f(x).
$$

Every such function invariant on the right by some open subgroup is
realized. Conversely the smoothness of $\tau$ and the translation law
ensure this invariance for every vector. The prescribed twisted action is

$$
E_{j(m)\cdot x}(Bw)=\omega_M(x)r(m)\pi(m)A E_x w,
$$

where the dot is the right action in the ambient twisted space $M$.

These internal coordinates specialize the section and twisted action
identities of `TwistedInduction` to zero parameter and remove the
temperedness and invertibility requirements on the inducing datum.
They retain the entire smooth section space so that one can apply the
column computation of `InductionKernel` to finite-length characters.
