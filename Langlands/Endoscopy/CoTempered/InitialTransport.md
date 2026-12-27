# Connected Aubert transport of multiplicities

The reconstruction in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124, uses Aubert duality on the initial case of §7.3. `InitialTransportStatement` is an auxiliary coefficient calculation for this argument. It uses the two exact Grothendieck group identities of Aubert's Théorème 1.7(2) in the form of `CanonicalRationalTheorem17Targets`.

Let $k$ be a nonarchimedean local field with the indicated topology and valuation relation. Let $D$ be a rational chart and $e$ a topological group isomorphism from its group of rational points to the packet group $L$. Assume every element belongs to `L.identity`. Use the measure pulled back from $L$ and the chart's standard parabolics, normalized induction $i_J$ and normalized Jacquet functor $r_J$. If the field has universe $u$, the representation spaces have universe $\max(u+1,r)$ for arbitrary $r$. Let $\pi$ be an irreducible admissible label of $L$ and $\pi^*$ its dual under `D.atGroup e hc`. In formulas on rational points both labels stand for their pullbacks. Write $[x:c]$ for the integer coefficient of the irreducible class $c$ in the exact finite-length class $x$, computed by `factorMap`.

Fix any subset $J$ of simple roots and use the unadjusted Levi operator $D_J$. There are two conclusions.

1. For any virtual Levi classes $q,q'$ with $D_J q=\pm q'$, one has
   $$|[i_J q:\pi]|=|[i_J q':\pi^*]|.$$
2. Given a finite enumeration of the relative Weyl group and a normalizer element $n$ lifting `longestRep` for $J$, let $J'$ be the associated subset. Put $A=\operatorname{conj}_n\circ D_{J'}$, from the associated Levi to the original Levi. Suppose $A$ is injective and sends each irreducible class to an irreducible class up to sign. For irreducible Levi labels $y',y$ with $A[y']=\pm[y]$, one has
   $$|[r_{J'}[\pi]:y']|=|[r_J[\pi^*]:y]|.$$

Absolute values allow virtual inputs in the first part. On actual finite-length objects they recover the usual Jordan–Hölder multiplicities. The second part retains the signed action on Levi labels as a hypothesis. The calculation does not identify any specific tensor product under that action or treat a disconnected orthogonal group.
