# Irreducible socle and cosocle attached to a segment

`IsKPSegmentSocle` and `IsKPSegmentHead` express that a given genuine
smooth representation realizes \(Z(\Delta)_\omega\) or \(L(\Delta)_\omega\),
respectively, in Kaplan, Lapid and Zou, Proposition 7.2. Both predicates
use the product in ascending order defined after Definition 7.1,
\(\Pi(\Delta)_\omega=(\rho\nu_\rho^a\times\cdots\times\rho\nu_\rho^b)_\omega\).

## Data

The field \(F\) is nonarchimedean local, with instances `Field`,
`ValuativeRel`, `TopologicalSpace` and `IsNonarchimedeanLocalField`. The
module takes \(n\in\mathbb N\) with `hn : (n : F) ≠ 0`,
`hA : ∀ a : rootsOfUnity n F, a ^ n = 1`, a family `K` of central
cocycles on \(\mathrm{GL}_s(F)\) with coefficients in `rootsOfUnity n F`,
a bimultiplicative pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F`, and
`c : ℤ`. Write `G s := (K s).pointwiseMul (determinantTwist H c)`
for the cocycle defining the cover \(G_s\). Each `D s` supplies
`LocalSplitData` for its projection and gives the topology on its
extension. `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)` fixes
the coefficient action.

The arguments are a `KPSegment` presentation `Δ` for this family,
a character `ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ`, and
a `GenuineSmoothRep` of the extension of `G Δ.degree` for `(D Δ.degree).topology` and
`ε`. The field, groups and representation spaces use the same universe.

## Predicates

Both predicates ask for a comparison `m` and a genuine smooth
representation `τ` of the covered Levi of `Δ.shape`, in the topology
from `D Δ.degree`. The comparison is
`NormalizedTwoCocycle.MapData` from
`blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c` to the
ambient cocycle `G Δ.degree`, over the block diagonal embedding and the
identity on the coefficients. The condition
`IsGenuineMetaplecticTensorProduct` makes `τ` an irreducible tensor
product witness for the ascending family `Δ.factors` and the ambient
character `ω`. The product in §5.2 of the source is normalized
induction of this tensor product. In Lean this is
`(kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ`.

- `IsKPSegmentSocle` applies `Classification.IsIrreducibleSocle` to
  the underlying representations of the induction and the proposed `Z`.
  The representation `Z` is irreducible and embeds in the induction,
  and every embedding with irreducible source has the same image.
- `IsKPSegmentHead` applies `Classification.IsIrreducibleHead` to
  the induction and the proposed `L`. The representation `L` is
  irreducible and is a quotient of the induction, and every surjection
  onto an irreducible representation has the same kernel.

The relations describe supplied realizations for a specified
`Δ` and `ω`. The source uses irreducible cuspidal \(\rho\),
the reducibility exponent of \(\rho\), and a compatible
\(\omega\). The segment presentation accepts any base and exponent,
so those properties of the segment are hypotheses in applications.
The witness condition on `τ` accounts for the character in the
metaplectic tensor product.

## Kazhdan–Patterson specialization

The definitions allow arbitrary `K`, `H`, `c` and local splittings
`D`. For the covers of §4.1 of Kaplan, Lapid and Zou, take \(F\)
containing a primitive \(n\)-th root of unity and use the \(n\)-th
Hilbert symbol for `H`, with the source's choice of normalization.
Take `K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, with
`hc s` the centrality of the kernel of `typeASteinbergProjection s F`
and `ψ s` a character of this kernel into `rootsOfUnity n F`
sending each `typeASteinbergDefect α x y` to `H⁻¹ x y`.
`steinbergKPCocycle_equiv` compares its extension with that of
`kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`.
This is the determinant-corrected pullback of Banks, Levy and
Sepanski, §3, for Steinberg symbol \(H^{-1}\). Multiplication by
`determinantTwist H c` gives the cocycle of parameter \(c\), by
`powerBruhatKPCocycle_apply`. The ranks of the twisted block covers
in the tensor product all equal `Δ.rank`, so the factors are on
the corresponding member of the same family. The open local
splittings `D s` are supplied as data, corresponding to the
splittings of Kazhdan and Patterson, Proposition 0.1.2 and p. 43.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The covers are
in §4.1, pp. 1061–1063 (PDF pp. 21–23), and the compatible tensor
product is in Remark 4.8 and (4.8), pp. 1065–1066 (PDF pp. 25–26).
The product and cuspidality are in §§5.2 and 5.4, pp. 1069–1070
(PDF pp. 29–30). The exponent is in Proposition 6.10 and the
paragraph after it, p. 1081 (PDF p. 41). The segment and its
representations are in Definition 7.1 and Proposition 7.2, p. 1082
(PDF p. 42). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
