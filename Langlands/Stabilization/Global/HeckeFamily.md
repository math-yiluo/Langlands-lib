# Hecke classes on compatible families

`HeckeFamilyStatement` passes from Arthur, *The endoscopic classification of representations*, §3.3, pp. 141–143, (3.3.6)–(3.3.10), to the families in §3.4, (3.4.11) and pp. 150–151. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 94–95, (4.3.13) and the discussion before Proposition 4.3.4.

`HeckeSystem.family` uses the test spaces, matching rows and stable evaluations of a [Hecke system](HeckeSystem.md) in the [compatible family](CompatibleFamily.md) construction. Each coordinate is labelled by an elliptic datum. Distinct embeddings can be retained as distinct indices. `representatives` takes the very same functions in the unrestricted Hecke spaces. `support` is the finite set of nonzero representatives. It may include representatives with vanishing stable orbital integrals.

Assume [exhaustion by levels](HeckeLevels.md), the [projection criterion](CompatibleFamily.md), admissibility of the system and existence of symmetric transfers. Then all the coordinate transfers exist and only finitely many stable images are nonzero for a given source. Every source $f$ admits a compatible family. At each coordinate where the symmetric stable image lifts back to the source, projection is surjective and gives `Embeds` for any spectral side with the stated identifications.

Let $A,A'_e$ be the class decompositions, $t_e$ the ambient transfer of Hecke classes and $q$ any grouping map. Write $p_*$ for summation over fibres of $p$. If each $A'_e$ is stable and `ClassIdentity` holds, then for every family $Y$ matching $f$ the conclusion `FamilyIdentity` is
$$
 q_* A(f)=\sum_{e\in\operatorname{supp}(Y)}
   \iota_e (q\circ t_e)_* A'_e(Y_e).
$$
This is simultaneous in the grouped class. In particular the right side uses no auxiliary choice of level. It retains the coefficients of the system without rescaling. This deduction assumes matching, stability and the level comparison. It does not identify the labels with a particular list of groups or establish the transfer and lifting hypotheses for them.
