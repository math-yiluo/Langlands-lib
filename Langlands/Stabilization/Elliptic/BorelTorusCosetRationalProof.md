# Rationality of a strongly regular Galois-stable class in a Borel-torus coset

The module `Langlands.Stabilization.Elliptic.BorelTorusCosetRationalProof` proves
`BorelTorusCosetRationalStatement` (module `Langlands.Stabilization.Elliptic.StableClassRationalSteps`),
the coset step of the proof of Theorem 4.1 of Kottwitz, *Rational conjugacy classes in reductive
groups* (Duke Math. J. 49, 1982). It has two theorems:

- `borelTorusCosetRational_of_stronglyRegular` derives `BorelTorusCosetRationalStatement` from
  `StronglyRegularStableClassRationalStatement` (module
  `Langlands.Stabilization.Elliptic.RationalTransferSteps`).
- `borelTorusCosetRational` proves `BorelTorusCosetRationalStatement`. It applies the first theorem
  to `stronglyRegularStableClassRational`, the proof of `StronglyRegularStableClassRationalStatement`
  in the module `Langlands.Stabilization.Elliptic.StronglyRegularStableClassRationalProof`.

Kottwitz proves the coset statement with Steinberg's cross-section, translated by $t$. The proof
here takes another route. It starts from the strongly regular case of Theorem 4.1 as a whole and
shows that a rational point in the class of $y = j(t)\, d(x)$ can be moved into the coset
$j(t)\, D(F)$. The module `Langlands.Stabilization.Elliptic.StronglyRegularStableClassRationalProof`
proves that case by realizing a twisted maximal torus over $F$ and applying `twistedTorusTransfer`
(Kottwitz 1982, Corollary 2.2). The coset statement is not used there.

## Setting

$F$ is a number field and $\bar F$ its algebraic closure. $G$ is quasi-split and the derived group
of every `Choice` $a$ of $G$ is simply connected. $d = $ `a.derivedInclusion` $: D \to G$ is the
derived subgroup. $j : T \to G$ is the torus of a Borel pair, $t \in T(F)$, $x \in D(\bar F)$ and
$y \in G(\bar F)$ with $y = j(t) \cdot d(x)$, where $j(t)$ is moved to $G(\bar F)$ by base change.
The centralizer of $y$ is represented by the base change of the maximal torus of $a$, and the class
of $y$ is Galois stable. The proof does not use the hypotheses `IsGeometricBorelSubgroup i` and
`IsBorelPair i j`.

## Proof of `borelTorusCosetRational_of_stronglyRegular`

1. **A rational point in the class.** `StronglyRegularStableClassRationalStatement`, applied to $a$ and
   $y$ with the centralizer and stability hypotheses, gives $\gamma_0 \in G(F)$ and $g \in G(\bar F)$
   with $g\, y\, g^{-1} = \gamma_0$ (both sides in $G(\bar F)$, $\gamma_0$ by base change).

2. **Points over $\bar F$ as points of $G$ over $\operatorname{Spec} \bar F$.** Write
   $b : \operatorname{Spec} \bar F \to \operatorname{Spec} F$ and $r$ for $b$ as a morphism of schemes
   over $\operatorname{Spec} F$. The multiplicative equivalence `baseChangeBasePointsEquiv b G` takes
   the $\bar F$-points of the base change of $G$ to the morphisms $\operatorname{Spec} \bar F \to G$
   over $F$. It takes the base change of a rational point $p$ to $r \circ p$; this is the definition of
   `baseChangeSectionHom`. It also commutes with composition with $d$
   (`baseChangeBasePointsEquiv_comp`). Write $J$, $X$ and $g'$ for the images of $j(t)$, $d(x)$
   and $g$. The equation of step 1 becomes $g'\,(J X)\,g'^{-1} = r \circ \gamma_0$.

3. **$j(t)^{-1}\gamma_0$ lies in $D$ over $\bar F$.** Put $p = j(t)^{-1} \gamma_0 \in G(F)$. Then
   $$r \circ p = J^{-1} (r \circ \gamma_0) = (J^{-1} g' J g'^{-1}) \cdot (g' X g'^{-1}).$$
   `IsDerivedSubgroup.containsCommutators` puts the commutator $J^{-1} g' J g'^{-1}$ in the range of
   $d$. The range of $d$ is normal (`IsDerivedSubgroup.isNormal`) and contains $X$, so it also
   contains $g' X g'^{-1}$. Hence $r \circ p$ lies in the range of $d$ on $\operatorname{Spec} \bar F$.

4. **Descent to $F$.** $d$ is a closed immersion, hence a monomorphism (`IsDerivedSubgroup.isRepresentedBy`).
   $b$ is surjective, flat and quasi-compact (`fieldExtension_fpqc`), hence an effective epimorphism.
   `SubgroupFunctor.mem_range_of_comp_mem_range` then gives $n \in D(F)$ with $d(n) = p$, that is,
   $\gamma_0 = j(t) \cdot d(n)$.

5. **Conclusion.** With this $n$ and the same $g$, $g\, y\, g^{-1}$ is the base change of
   $\gamma_0 = j(t) \cdot d(n)$, which is the conclusion of `BorelTorusCosetRationalStatement`.
