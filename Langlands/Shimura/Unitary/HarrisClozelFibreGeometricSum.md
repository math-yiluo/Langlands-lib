# The geometric terms of one regular twisted norm fibre of the norm-one division group

The geometric side of the twisted simple trace formula on the norm-one subgroup `Nd` of the Harris division group is a sum of orbital terms `vol((Γ ∩ C) \ C) · O_γ(f)`, one for each rational twisted class. Here `Γ` is `rationalNormOneSubgroup F Gd`, `C` the twisted centralizer of a representative `γ`, and the involution is `divisionNormOneInvolution D`. This module adds up the terms of the classes that meet one regular twisted norm fibre. The sum is half the total weight of the quadratic idèle norm classes of that fibre, times the volume of the quotient `(Γ ∩ C₀) \ C₀` of the fibre centralizer `C₀` by its rational points. This is the factor `1/2` of Clozel (1991, §4.3, pp. 122–125, (4.9)–(4.14) and Lemma 4.6). The argument is derived and is not in Clozel's text. It works with one exact regular norm fibre, the classes and weights of `HarrisClozelNormOneFibreClasses`, and the rational points of `HarrisClozelRationalFibreClasses`. The division section takes `D : CentralSimpleUnitaryData E F A n`, whose definition requires `1 < n`.

## Terms at points with a given twisted centralizer

`G` is a Hausdorff, locally compact, second countable topological group with its Borel σ-algebra, `Γ` a discrete subgroup, `θ : G →* G` continuous, and `μG` a left-invariant measure.

- `twistedOrbitalTerm_eq_of_twistedCentralizer_eq`: let `γ` be twisted conjugate under `Γ` to a point `x` with `h : twistedCentralizer θ x = C₀`. Take any admissible triple at `γ`, and an admissible triple `(μ₀, ν₀, νΓ₀)` on `C₀`, `C₀ \ G` and `(Γ ∩ C₀) \ C₀`. Then the two volumes are finite together, and `twistedOrbitalTerm Γ θ γ νC νΓC φ` equals `(νΓ₀ univ).toReal` times the orbital integral at `x` for `transportOrbitQuotientMeasure h ν₀`. After substituting `h`, this is `twistedOrbitalTerm_eq_of_isTwistedConjugate`.
- `exists_ne_zero_of_twistedOrbitalIntegral_ne_zero`: if the twisted orbital integral of `φ` at `γ` is nonzero, then `φ (twistedConj θ y γ) ≠ 0` for some `y`. Otherwise the orbit function is zero (`twistedOrbitFunction_eq_zero`).

## The terms of one fibre

The setting is that of `HarrisClozelNormOneFibreClasses`. `A` is central over `F`, `δ` a unit with regular twisted norm, `K` the fixed field and `L` the norm centralizer field. `C₀` is `divisionNormOneFibreCentralizer D δ`, and `μG`, `μC`, `ν` are compatible measures on `Nd`, `C₀` and `C₀ \ Nd`. The weight of a class `q` is `divisionNormOneFibreClassWeight D δ ν f q`.

For a family `r : Fin m → Γ`, the finite set `divisionFibreIndices D δ r` consists of the indices `j` such that `r j` is twisted conjugate under `Γ` to a rational norm-one point whose image `coord x` in the adelic tensor units has twisted norm `N₀`, the twisted norm of `δ`. These are the rational points of the fibre. `mem_divisionFibreIndices` states this membership condition.

`exists_sum_fibre_twistedOrbitalTerm_eq_half` assumes `D.IsDivision`, that the division group is connected reductive, and that the real sign translation at a real place `w` of `K` preserves the fibre orbital integrals. It takes a family `r : Fin m → Γ` and writes `J` for `divisionFibreIndices D δ r`. The points `r j` are pairwise not twisted conjugate under `Γ`. Every rational point at which `f` does not vanish identically on the twisted class is twisted conjugate to some `r i`; these are the conditions of `ContributingTwistedClasses`. The statement also takes admissible triples `(μCj j, νC j, νD j)` at each `r j`, and a measure `νΓ` on `(Γ ∩ C₀) \ C₀` compatible with `μC` and counting measure. It gives a finite set `S` of classes, consisting exactly of the classes of nonzero weight, with

`∑ j ∈ J, twistedOrbitalTerm Γ θN (r j) (νC j) (νD j) f = (νΓ univ).toReal * ((∑ q ∈ S, weight q) / 2)`.

The proof:

1. For `j ∈ J` choose a rational point `x_j` of the fibre twisted conjugate to `r j`. Its twisted centralizer is `C₀` (`divisionNormOne_twistedCentralizer_eq_fibreCentralizer`). By the first statement above and `divisionNormOneFibreClassWeight_class`, the term at `r j` is `(νΓ univ).toReal` times the weight of the class `c j` of `x_j`.
2. `c` is injective on `J`. Equal classes make `x_i` and `x_j` twisted conjugate under `Γ` (`isTwistedConjugate_rationalNormOne_iff_fibreClass_eq`), and then so are `r i` and `r j`. Each `c j` is principal (`exists_divisionNormOneFibreClass_rationalNormOne_eq_principal`).
3. Every principal class `q` of nonzero weight is some `c i`. By `exists_rationalNormOne_fibreClass_eq_principal`, `q` is the class of a rational fibre point `x`. Its orbital integral is the weight of `q`, which is nonzero. So `f` does not vanish on the twisted class of `x`, and `x` is twisted conjugate to some `r i`. Then `i ∈ J`, and `x_i` and `x` have the same class.
4. Hence only finitely many principal classes have nonzero weight. The sum over `J` is the sum of the weights over the principal classes in `S`, and `exists_sum_principal_divisionNormOneFibreClassWeight_eq_half` makes this half the sum over `S`.
