# Duality under localization and the block comparison

These are derived statements in `Langlands.Endoscopy.Parameter.GlobalGL` using the [formal GL definitions](GlobalGL.md). The source is C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, §2.2 pp. 14–15 on $\Psi^+$, §2.3 pp. 15–17 (2.3.1)–(2.3.5) and pp. 18–19 on localization. The two general statements are defined here without proofs.

## LocalizationStatement

For any graded cuspidal input and any multiset $s$, the target asserts involutivity and degree preservation of $s\mapsto s^*$, and equivalence of $s=s^*$ with equal counts on dual blocks. This is the multiset version of the involution on distinct summands preserving multiplicities on p. 17.

For either `LocalKind`, a group $W$ with a topology and component families with values in the appropriate `LClass`, the local conclusions are as follows.

* Each localization has degree $\deg s$, independently of duality. In particular both sides of a split pair have this degree.
* With `Compatible D f f`, the sums $f(s)$ and $f(s^*)$ are conjugate dual for $D$.
* With ordinary duality compatibility from $f$ to $g$ and from $g$ to $f$, the split pair $(f(s^*),g(s^*))$ is termwise dual to $(g(s),f(s))$ in this order.

Here $f(s)$ abbreviates `localize f s`. These extensions from cuspidal classes use the unchanged Arthur dimensions and occurrencewise matching. Substituting $s^*=s$ gives the formal self-dual consequences of pp. 18–19. The target separates the local correspondence and its duality compatibility from this combinatorial implication.

## BlockRealizationStatement

For either place type and any group with topology, each local block of degree $mn$ must have a unique `PlusClass` realizing the tensor matrix of `GlobalGL` for every L-representative. This expresses the representation content of the simple tensor in §2.3 after localization. Existence requires a homomorphism satisfying `IsRepresentation`. The intended comparison uses the polynomial symmetric power action, with the Weil restriction a sum of $n$ copies of the given restriction. Changes of basis on the L-representative act by tensoring with the identity. No direct-sum classification, Ramanujan bound or unitary base change follows as part of this target.

## Checked specializations

`Examples.labels` has one fixed label `none` and two labels `some false`, `some true` exchanged in every rank. These are formal test classes.

* `repeated` has two copies of $(2,\mathrm{none},2)$. The examples check multiplicity two, degree eight, self-duality and the list $[1/2,-1/2]$. At a finite place both copies have label $f_2(\mathrm{none})$. Given `BlockRealizationStatement` and any rank-two L-representative $\phi$ for one copy, the specialized term extracts a degree-four `PlusRep` at $((w,d),a)$ with the entries of $\phi(w,d)$ times `arthurEntry 2 a`.
* `pair` consists of the two moving labels with $m=n=1$. The examples check that duality moves the first block, swaps the two occurrences, and fixes the generic sum of degree two. At a split archimedean place they compute the pair for the dual with two arbitrary component maps. Given `LocalizationStatement` and both compatibilities, rewriting by self-duality yields `DualSums (.untwisted W) (localize g pair) (localize f pair)`.
