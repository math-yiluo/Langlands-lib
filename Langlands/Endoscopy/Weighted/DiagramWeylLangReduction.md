# The Weyl–Lang statement from integral transport and periodic representatives

The module proves two results in the namespace `Langlands.Endoscopy.Weighted`.

* `DiagramWeylLangReduction.exists_coboundary_of_periodicDefect` is the Lang
  equation for `diagramFrobenius`.
* `diagramWeylLang_of_periodic` derives
  [`DiagramWeylLangStatement`](DiagramWeylLang.md) from
  [`DiagramIntegralTransportStatement`](DiagramIntegralTransport.md) and
  [`DiagramWeylPeriodicStatement`](DiagramWeylPeriodic.md).

The module does not prove either hypothesis of `diagramWeylLang_of_periodic`.

Notation: $F$ is a nonarchimedean local field of characteristic zero,
$\sigma$ is `diagramFrobenius F`, $H$ is connected reductive with reductive
integral model $M$, and $K$ is `unramifiedUnit M` inside
$H(F^{\mathrm{sep}})$.

## Lang equation for `diagramFrobenius`

`exists_coboundary_of_periodicDefect` takes a connected reductive $G$ with
reductive model $M$ and a point $a\in K$ satisfying
`PeriodicDefect (diagramFrobenius F) a`. It produces $b\in K$ with
$\sigma(b)^{-1}b=a$.

This is the Lang direction of `UnramifiedUnitLangStatement`. The Library's proof
`unramifiedUnitLang` establishes it for a Frobenius lift obtained inside that
proof from `exists_fixedField_arithmeticFrobenius F`. The statement it proves
only asserts that some lift exists, so it does not apply to
`diagramFrobenius F` directly. The proof here repeats the Lang argument of
`unramifiedUnitLang` with the chosen lift. It unfolds `diagramFrobenius F` to
`φ.liftNormal (SeparableClosure F)`, where
`φ = (exists_fixedField_arithmeticFrobenius F).choose`. It takes the density of
the powers of `φ` and its action on residues from `.choose_spec`, and
generalizes `φ` to a variable. Then it follows the same steps as
`unramifiedUnitLang`, using that proof's lemmas in the namespace
`Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof`.

1. `exists_finite_definedOver` gives a finite Galois level $E\le F^{\mathrm{nr}}$
   over which $a$ is defined. `exists_root_frobenius` gives an unramified root
   of unity $\zeta$ on which $\sigma^l$ acts trivially only if the period $n$
   divides $l$.
2. `GaloisCocycle.exists_finiteDimensional_isGalois_between` gives a finite
   Galois unramified $E'\supseteq E(\zeta)$. Over $E'$, $a$ comes from a point
   $a'$. The restriction $s$ of $\sigma$ to $E'$ generates $\mathrm{Gal}(E'/F)$
   (`exists_pow_restrictNormal_eq`), and the twisted products of $a'$ along $s$
   depend only on the power of $s$ (`twistedProduct_eq_of_pow_eq`).
3. The inverse twisted products then form a cocycle of $\mathrm{Gal}(E'/F)$
   with integral values (`twistedProduct_cocycle`). The Library's integral
   cocycle vanishing `localUnramifiedIntegralCocycleVanishing` (the local
   unramified case of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*,
   Lemma 8.1.4) makes it a coboundary $f\,s(f)^{-1}$ with $f$ integral.
4. Evaluating at $s$ gives $a'=s(f)f^{-1}$. Hence $b=f^{-1}$, mapped to
   $F^{\mathrm{sep}}$, lies in $K$ and satisfies $\sigma(b)^{-1}b=a$.

## The reduction

`diagramWeylLang_of_periodic` assumes `DiagramIntegralTransportStatement` and
`DiagramWeylPeriodicStatement` and proves `DiagramWeylLangStatement`. Let $T$,
$Q$ and $U$ be as in that statement, and let $x\in H(F^{\mathrm{sep}})$
normalize $U$.

1. `simplyConnectedDerivedCoverExistence` gives a simply connected derived
   cover $C\to D\to H$. Integral transport for this cover and $M$ gives a
   reductive model $L$ of $C$. It also gives the equality
   `unramifiedUnit L = (unramifiedUnit M).comap j ⊓ …`, where $j$ is the map
   on points over $F^{\mathrm{sep}}$.
2. `IsIntersectedModel t Q M` provides that $Q$ is reductive and a
   homomorphism of models $Q\to M$ over $t$. Hence the last clause of
   integral transport applies with both tori equal to $T$ and both models
   equal to $Q$. It gives $h$ in `unramifiedUnit L` with
   $j(h)\,a\,j(h)^{-1}=x\,a\,x^{-1}$ for all $a\in U$. Put $n=j(h)$. Then
   $n\in K$ by the equality in step 1, and $n$ normalizes $U$ because it
   agrees with $x$ on $U$.
3. `DiagramWeylPeriodicStatement` gives $c\in K$ such that $c^{-1}$ has
   periodic defect and $cac^{-1}=nan^{-1}$ for $a\in U$.
   `exists_coboundary_of_periodicDefect`, applied to $c^{-1}\in K$, gives
   $b\in K$ with $\sigma(b)^{-1}b=c^{-1}$.
4. Put $g=b^{-1}\in K$. Then $g\,\sigma(g)^{-1}=b^{-1}\sigma(b)=c$, so for
   $a\in U$
   \[
     g\sigma(g)^{-1}\,a\,(g\sigma(g)^{-1})^{-1}=cac^{-1}=nan^{-1}=xax^{-1}.
   \]
