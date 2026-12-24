# Coroots under the transport data of a realized chart: statement

Module `Langlands.Endoscopy.Weighted.FacetChartCorootStatement`.

It states `Langlands.Endoscopy.Weighted.Facet.ChartCorootStatement`. Let `D` be a based
root datum, `R` a set of its root indices, `k` a finite field and `F` a nonarchimedean
local field, with a field frame `A`, a tame frame `B` and a tame grading `P`. Let a chart
`C : Chart R P` realize a transport table `t : Transport R k` (`C.Realizes t`, module
`Langlands.Endoscopy.Weighted.FacetChart`). Then for every tame operator `τ`, every root
index `a ∈ R` and every character `χ ∈ D.X`,

`⟨t.weight τ χ, (t.index τ a)^∨⟩ = ⟨χ, a^∨⟩`.

Here `⟨·,·⟩` is the root pairing `D.datum.toLinearMap` of `D` and `a^∨` is the coroot
`D.datum.coroot a`. All the data are bound inside the proposition: the universes `i x y`
of the based datum, `r` of `k` and `u` of `F` are its universe parameters, the
structures on `k` and `F` are instance binders, and `C` and `t` are implicit binders
determined by the hypothesis `C.Realizes t`.

## Meaning

A transport table gives, for each tame operator `τ`, an automorphism `t.weight τ` of the
character lattice and a permutation `t.index τ` of `R`. The field `Transport.root` says that
`t.weight τ` carries the root of `a` to the root of `t.index τ a`. The statement adds the
dual property for realized charts: the contragredient of `t.weight τ` carries the coroot
of `a` to the coroot of `t.index τ a`. Together, the two say that `t.weight τ` and
`t.index τ` preserve both the roots and the coroots indexed by `R`.

Origin: this is part of the comparison of the tame inertia action on a split group with
its action on the root datum, in J. Fintzen, *On the Moy–Prasad filtration*, J. Eur. Math.
Soc. 23 (2021), Theorem 4.1.1, pp. 4048–4050. There the inertia acts on the root datum of a
split maximal torus through automorphisms of the root datum, so it preserves the pairing of
roots and coroots. The statement is the form of this fact that the Library's chart data
need. It is an intermediate statement of the Library and does not appear verbatim in the
source. This file states the proposition and does not prove it.
