# Rank and Swan conductor of the local Fourier transform

`LocalFourierZeroInfinityRankSwanStatement` is the `LocalFourierRankSwan`
row of [the local Fourier design](../../../notes/henniart/laumon-local-fourier-weil-conjectures-design.md), §4.6.
Fix a finite field \(k\), a prime \(\ell\) different from its characteristic
and a nontrivial additive character \(\psi\) of \(k\) with values in
\(\overline{\mathbf Q}_\ell^\times\). For any continuous finite-model
representation \(V\) of the arithmetic Galois group of the punctured
origin trait, let \(r\) be its rank and \(s\) its Swan conductor.
Then \(\mathcal F^{(0,\infty')}_\psi(V)\) is a continuous finite-model
representation at the dual infinity of rank \(r+s\) and Swan conductor
\(s\). The rank and Swan identities apply to every \(V\).
[Laumon 1987, (2.4.3)(i)(b), p. 163 and (2.5.5), pp. 167–169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The input is an arithmetic lisse sheaf on the punctured origin trait.
`fieldMonodromyRepresentation` takes its actual stalk representation.
The field monodromy comparison provides such a sheaf for every
continuous finite-model representation up to an intertwining
isomorphism. The two conductors are `ladicSwan` for the restrictions to
the completed traits along `completionRestriction`.

The output uses `localFourierZeroInfinity`, the degree-one stalk of
the unshifted kernel with phase \(t/t'\), where \(t=x\) and \(t'=1/x'\).
Two auxiliary definitions of this module describe it as a representation:

- `localFourierStalkScalars` regards a module over the global sections of
  the condensed coefficient ring as a \(\overline{\mathbf Q}_\ell\)-vector
  space, by restriction of scalars along the constant-section homomorphism
  `Profinite.PadicAlgCl.constRingHom`. This is the restriction used by
  `IsContinuousFiniteModelStalk` in the module `NearbyCycleContinuity`.
- `IsLocalFourierStalkIdentification` says that a linear isomorphism from
  a finite-dimensional representation onto such a stalk intertwines the
  representation with every given arithmetic action map.

The statement quantifies over every compatible system
`S : LocalFourierSystem k` of maps on the chosen vanishing cycles, whose
action maps `localFourierZeroInfinityAction` give the arithmetic Galois
action on the stalk. The kernel is extended by zero from the punctured
target `T × η'`, so the special-fibre term of its vanishing-cycles
triangle is zero, and the action maps of a compatible system are the
third components of maps of triangles whose other components are zero and
the canonical nearby-cycles action. Hence they do not depend on the
system. The tame statements of the module `LocalTameFourier` quantify over
the systems in the same way. Finiteness, continuity and existence of a
finite model are part of the conclusion for the stalk, not hypotheses.
[Laumon 1987, (2.4.1)–(2.4.2.3), pp. 162–163](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

In (2.5.5) the canonical extension is tame at infinity. Stationary phase
and tame vanishing identify the transformed monodromy there with the
local transform at the origin. The generic rank formula gives \(r+s\).
Grothendieck–Ogg–Shafarevich uses the tame monodromy at the dual origin,
the rank of the dual origin term and vanishing of the compactly supported
cohomology to give Swan conductor \(s\) at the dual infinity.
[Laumon 1987, (2.5.5), pp. 167–169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## External declarations

The following are the direct dependencies from `weil-conjectures`
(`a25955cde4f85f67bef3149a6efc3efe20c22132`) in the elaborated types and
values. Each reports `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`, except `CategoryTheory.MonObj.Γ`, which reports no axioms.

- `AddCommGrpCat.monoidalCategory`, `AddCommGrpCat.monoidalClosed`,
  `AddCommGrpCat.monoidalPreadditive`, `AddCommGrpCat.symmetricCategory`
- `AlgebraicGeometry.ProEtale.LisseSheaf`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.MonObj.Γ`, `CategoryTheory.MonObj.Γ.instRing`,
  `CategoryTheory.Sheaf.monObj_sheafCompose_obj`, `CategoryTheory.Sheaf.monoidalPreadditive`
- `Profinite.PadicAlgCl.constRingHom`, `Profinite.padicAlgClCondensedRing`,
  `Profinite.padicAlgClRingObj`, `Profinite.padicIntegersRingObj._proof_1`,
  `Profinite.padicIntegersRingObj._proof_2`
- `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules`,
  `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`
- `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration.0.essentiallySmallSelfInstance`
