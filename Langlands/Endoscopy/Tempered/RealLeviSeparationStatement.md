# Real characters on invariant Hecke tests

`Langlands.Endoscopy.Tempered.WeakGlobalization.RealLeviSeparationStatement` gives a sufficient criterion for the local independence input of `LeviIsolationStatement`. It treats one real place at a time.

## Tests and ordinary classes

`RealPlace` fixes a real reductive group with maximal compact subgroup $K$, a Haar measure and an involutive group automorphism $\theta$ preserving the measure and the smooth compactly supported bi-$K$-finite functions (`Raw`). `allowed` consists of the fixed tests under pullback by $\theta$. For an even special orthogonal group one can use an involutive outer representative preserving these data. With the identity involution all raw tests are allowed.

`Spectrum` indexes a finite family of Hilbert representations $\pi_i$ by ordinary classes and specifies an involution $i\mapsto\bar i$. `Regular` requires the following inputs.

* Each representation is admissible for $K$, unitary and irreducible. The representations are pairwise inequivalent and have global characters for the given measure, in the sense of the real reductive group character theory in the Library.
* A continuous linear equivalence transports $\pi_i(g)$ to $\pi_{\bar i}(\theta g)$.
* For every smooth compactly supported $f$ and every choice of finitely many Harish-Chandra vectors in each representation, one common raw test acts in each representation as $P_i\pi_i(f)P_i$. Here $P_i$ is a finite-rank contractive idempotent fixing the prescribed vectors. This is the explicit test algebra hypothesis `Compresses`. It permits the projections to depend on $f$ and on all the prescribed sets. A construction using common finite $K$-type cutoffs would have to verify the simultaneous action identity.

The first conclusion is linear independence over $\mathbb C$ of `rawTrace`, the ordinary characters evaluated on `Raw`.

## Inducing members and stabilizers

`Fibres` assigns each ordinary class to an inducing member $m$ of a finite set $M$. The assignment is constant on outer orbits. Each $m$ has a nonempty finite family of occurrences $k\in J_m$ with ordinary classes $i(m,k)$ assigned to $m$. Repetitions are permitted. One may include additional outer translates in the spectrum to make the involution available.

For any nowhere zero weights satisfying $w_{\bar i}=w_i$, the second conclusion is linear independence, as functions on `allowed`, of

$$
  T_m(t)=\sum_{k\in J_m} w_{i(m,k)}\operatorname{tr}\pi_{i(m,k)}(t).
$$

The assignment separates different inductions even after identifying conjugates. In a two-element orbit the two ordinary traces agree on invariant tests. In a singleton orbit the stabilizer is the whole involution group. Pullback symmetrization counts both terms there too. The formula counts actual occurrences, with no division by orbit size and no choice of a second copy for a fixed class.

## Origin and scope

This is a derived local criterion for the restricted comparison. Arthur groups constituents by induction and varies real tests in the comparison of the intertwining expressions. Mok uses the corresponding comparison for unitary groups. The weights allow the constituent pairings at a chosen base point to remain inside the induction sum. The criterion assumes the representation data, disjointness in the indicated sense and the simultaneous compression property. It does not establish those facts for a particular real packet or assert a local intertwining relation.

* Arthur, *The Endoscopic Classification of Representations*, (6.1.5), §6.4, pp. 332–333, 335–336, especially (6.4.3), (6.4.7–8), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §7.4, pp. 203–204, 207–208, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
