# Reduction of the good position of the connected centralizer

`CentralizerModelReductionStatement` is the implication

```
IntegralFixedStatement → FixedLeviCentralizerStatement →
  ReductiveModelTorusStatement → CentralizerModelStatement
```

with the first three statements in universe `u` and
`CentralizerModelStatement` in universes `u`, `v`, `w`. The statements are:

- `IntegralFixedStatement` (`Langlands.Endoscopy.Weighted.IntegralFixed`):
  a tame automorphism of a reductive model gives a reductive model of the
  neutral fixed group, by intersection.
- `FixedLeviCentralizerStatement`
  (`Langlands.Endoscopy.Weighted.FixedLeviCentralizer`): the connected fixed
  group of a stable Levi subgroup of a stable parabolic subgroup is the
  centralizer of a split torus in the connected fixed group of the ambient
  group.
- `Langlands.Geometry.Building.ReductiveModelTorusStatement`
  (`Langlands.Geometry.Building.ReductiveModelTorus`): a reductive model
  contains a torus over the integers with maximally split generic fibre.
- `CentralizerModelStatement`
  (`Langlands.Endoscopy.Weighted.CentralizerModel`): good position of the
  connected centralizer \(D=G_\eta\) of a prime-to-\(p\) point \(\eta\) of
  the twisted Levi coset (Waldspurger, *À propos du lemme fondamental
  pondéré tordu*, Math. Ann. 343 (2009), §4.3, p. 142).

This file states the implication and does not prove it. It is a
decomposition of Waldspurger's assertion into the three results above, not
a statement from the literature.

## How the three results combine

Let `T : TwistedLeviModel B U m` and `P : CentralizerPoint T i j`, with
\(\eta=x\cdot\delta\) and \(\alpha=\mathrm{Ad}(\eta)=\mathrm{Int}(x)\circ\delta\)
(`P.adjoint`).

1. **The model of \(D\).** The reductive models in `T` make \(G\) and \(M\)
   connected reductive. The realization turns \(j(\eta)^n=1\) into
   \(\alpha^n=1\) on rational points, hence on \(G\), since the rational
   points of a connected reductive group over a local field are dense. The
   automorphism \(\alpha\) extends to the model of \(G\): \(\delta\) does by
   the field `act`, and \(\mathrm{Int}(x)\) does since \(x\) is an integral
   point. `P.incl` is a neutral representative of the fixed group of
   \(\alpha\) (field `represents`). `IntegralFixedStatement` then gives the
   reductive model of \(D\) with integral points \(K\cap D(F)\), together
   with a closed map of models to the model of \(G\).
2. **The fixed group of the Levi.** The same argument for
   \(\alpha_M=\mathrm{Int}(x)\circ\delta_M\) on \(M\), with the field `actM`,
   gives a reductive model of \(D_M=(M^{\alpha_M})^\circ\). The bound
   `WaldspurgerGroupBound F M` follows from the one for \(G\), since
   \(\dim M\le\dim G\).
3. **The torus.** `ReductiveModelTorusStatement` applied to the model of
   \(D_M\) gives a maximally split maximal torus \(T^*\) of \(D_M\) and a
   torus over \(\mathcal O_F\) extending it.
4. **Maximally split in \(D\).** The automorphism \(\alpha\) preserves the
   generic fibre of the parabolic subgroup of `T` and its Levi subgroup.
   `FixedLeviCentralizerStatement` makes \(D_M\) the centralizer in \(D\) of
   a split torus. By `isMaximallySplitMaximalTorus_comp_centralizer`
   (`Langlands.Geometry.Building.UnramifiedZeroCentralizer`), \(T^*\) is a
   maximally split maximal torus of \(D\).
5. **The torus in the model of \(D\).** The torus over \(\mathcal O_F\)
   maps to the model of \(G\) through the models of \(D_M\) and \(M\). Its
   generic fibre lands in \(D\), the model of \(D\) is a closed subgroup of
   the model of \(G\), and the torus is flat over \(\mathcal O_F\). So the
   map factors through the model of \(D\).
