# Proof of `OmegaMinimalOpenStatement`

The theorem `Langlands.AbelianScheme.omegaMinimalOpen` proves the Library statement
`Langlands.AbelianScheme.OmegaMinimalOpenStatement`. Let `R` be a discrete valuation ring with
fraction field `K`, `B` an abelian variety over `K`, and `W` a smooth, separated, quasi-compact
`R`-scheme of finite type with the weak Néron mapping property and an isomorphism
`e : B ≅ W_K` over `K`. Then `W` has an open subscheme `U` containing the generic fibre and
meeting the closed fibre with the following property. For every smooth `R`-scheme `Z`, every
`K`-morphism `a : Z_K ⟶ B`, every open `V` of `Z ×_R U` and every `R`-morphism `v : V ⟶ W` whose
restriction to the generic fibre is `(z, x) ↦ e (a(z) · e⁻¹(x))`, the morphism `v` takes values
in `U`, and `(z, x) ↦ (z, v(z, x))` is a flat morphism `V ⟶ Z ×_R W`. The module contains no
`sorry` and no new axioms.

The proof adapts arguments of Bosch, Lütkebohmert and Raynaud, *Néron Models*, 1990, §4.3, to
one given weak Néron model `W` and an arbitrary smooth parameter scheme `Z`:

- the open `U` is built from the order `ord_ζ` defined before Lemma 1 and from the minimum taken
  in the proof of Proposition 2 (i) (printed pp. 104–105);
- the image and flatness conclusions use the order comparison of Lemma 1 (printed pp. 104–105).

In BLR, Proposition 4 (iii) (printed pp. 106–107) applies this order comparison to individual
translations over the discrete valuation ring at a generic point of the special fibre of `Z`,
and obtains open immersions of the glued minimal model. Here the comparison is carried out on
affine charts of `V` for the given extension `v`. The translation-invariant frame used for this
corresponds to BLR §4.2, Propositions 1 and 2 and Corollary 3 (printed pp. 100–102). The step
from an invertible determinant to étaleness is the Jacobian criterion of BLR §2.2,
Corollary 10 (printed p. 41). The proof works with orders of units at all points of the special
fibre and with bases of differential forms on affine charts.

## Proof

1. **An invariant frame.** `exists_translationInvariantFrame_of_iso B e` (module
   `InvariantFrameTransfer`) gives a global frame `E'` of the relative one-forms of `W_K` over
   `K`, indexed by a finite type `κ`. Its members are invariant under the families of
   translations `(t, x) ↦ e (s(t) · e⁻¹(x))` (Over form of the theorem).
2. **The special fibre is nonempty.**
   `exists_closedFibre_point_of_weakNeronMappingProperty` (module `WeakNeronClosedFibrePoint`).
3. **The open `U`.** With a uniformizer `π` (`IsDiscreteValuationRing.exists_irreducible`),
   `exists_frame_minimal_open` (module `SmoothDvrFrameCharts`) gives charts `N w` with bases
   `η w` of `Ω_{W/R}` indexed by `κ`, the frame determinants `c w`, an open `U` and the minimal
   order `n₀`. `U` contains the generic fibre and a point of the special fibre. At special
   points `w`, the order of `c w` is at least `n₀`, with equality iff `w ∈ U`. This gives the
   first two conditions of the statement.
4. **The flatness condition.** Given `Z`, `z`, `a`, `V` and `v`, set
   `pZ = V.ι ≫ pullback.fst z (U.ι ≫ W.hom)` and
   `x = V.ι ≫ pullback.snd z (U.ι ≫ W.hom) ≫ U.ι`. The map `(pZ, x) : V ⟶ Z ×_R W` is `V.ι`
   followed by `pullback.map` of the open immersion `U.ι`, hence an open immersion
   (`Scheme.pullback_map_isOpenImmersion`). `pZ` is smooth as a composite of an open immersion
   and a base change of the smooth `U.ι ≫ W.hom`, so `pZ ≫ z` is flat. The hypothesis of the
   statement, applied to the generic fibre `V_K = pullback (pZ ≫ z) (Spec K ⟶ Spec R)`, gives a
   morphism `vK : V_K ⟶ W_K` over `K` restricting `v`, namely
   `(lift (f ≫ a) (ξ ≫ e.inv) ≫ μ ≫ e.hom).left`. The Over form of step 1 shows that `vK` and the
   restriction of `x` transport the members of `E'` in the same way. `mem_and_flat` (module
   `SmoothDvrFrameEtale`) then gives `v y ∈ U` for every `y`, and flatness of
   `pullback.lift pZ v _ : V ⟶ Z ×_R W`, which is the morphism of the statement.

   Inside `mem_and_flat`, the analogue of Lemma 1 is a chart identity. Let `y ∈ V` lie on the
   closed fibre and `G ∋ y` be a small affine open. Let `b` be the determinant, on `G`, of the
   map of relative differentials induced by `(pZ, v)`, computed in the bases transported from
   the charts of `v y` and `x y`. Let `n` be the order at `v y` and `n₀` the order at
   `x y ∈ U`, so `n₀ ≤ n`. The frame identity on the generic fibre, after cancelling `π^{n₀}` in
   `Γ(V, G)[1/π]`, gives `π^{n − n₀} · u · b = u₀` in `Γ(V, G)` with units `u`, `u₀`. Since
   `π` is not a unit at the closed-fibre point `y`, this forces `n = n₀`, so `v y ∈ U`, and `b`
   is a unit. An invertible `b` makes `(pZ, v)` étale near `y` by the Jacobian criterion. At
   points of the generic fibre `π` is a unit, and `b` is a unit directly.

## Dependencies

The proof imports `InvariantFrameTransfer` and `WeakNeronClosedFibrePoint` (with their imports
`TranslationFrameInvariance`, `GlobalFrameInvariance` and `RelativeFormTransport`),
`SmoothDvrFrameEtale` and `SmoothDvrFrameCharts` (with `FormTransportKaehler`, `FormTransportDet`,
`FormallyEtaleChartFlat`, `SmoothDvrUnitOrder` and `UniformizerUnitOrder`).
