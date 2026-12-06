# Splitting Kubota's cover

## Result

The theorem `Langlands.Covering.BrylinskiDeligne.kubotaCoverSplitIff` proves
`Langlands.Covering.BrylinskiDeligne.KubotaCoverSplitIffStatement.{u, v}` at
arbitrary universe levels `u` (the field) and `v` (the coefficient group). The statement is in
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic`.

The statement reads as follows. Let \(F\) be a field and \(A\) a commutative
group. A Steinberg symbol `s : SteinbergSymbol F A` is bimultiplicative
on \(F^\times\) and satisfies \(s(a,b)=1\) whenever \(a+b=1\). Kubota's cover
`KubotaCover s` is the central extension of \(\mathrm{SL}(2,F)\) by \(A\) defined
by Kubota's factor set `kubotaCocycle s`. The cover has a group homomorphism
\(\sigma:\mathrm{SL}(2,F)\to\) `KubotaCover s` with
`projection (kubotaCocycle s) (σ g) = g` for all \(g\) if and only if
\(s(a,b)=1\) for all \(a,b\in F^\times\).

The auxiliary declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.KubotaCoverSplitIff`.

- `isCentralExtension_projection` shows that the projection of `KubotaCover s`
  is a central extension projection in the sense of
  `Langlands.GroupTheory.IsCentralExtension`.
- `symbol_eq_one_of_section` proves triviality of \(s\) given a homomorphic
  section and a unit \(t\) with \(t^2\ne 1\).
- `sectionHom` gives the distinguished section `sectionMap (kubotaCocycle s)`
  as a group homomorphism for the trivial symbol.

## Notation

In the Steinberg group `TypeASteinbergGroup 1 F` of \(\mathrm{SL}_2\), write
\(x_\alpha(t)\) for the root generator `SteinbergGroup.rootGenerator` at the root
\(\alpha\). The torus word is
\(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\), where
\(w_\alpha(a)=x_\alpha(a)x_{-\alpha}(-a^{-1})x_\alpha(a)\). The torus defect at
the upper root \(\alpha\) is
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) (`SteinbergGroup.torusDefect`).
The homomorphism `typeASteinbergProjection 1 F` sends \(x_\alpha(t)\) to the
corresponding transvection of \(\mathrm{SL}(2,F)\).

## Proof

### A homomorphic section for the trivial symbol

If \(s(a,b)=1\) for all \(a,b\), Kubota's factor set
\(s(x(g),x(h))\,s(-x(g)^{-1}x(h),x(gh))\) is identically \(1\)
(`kubotaCocycle_apply`, `kubotaFactor_apply`). By `sectionMap_mul`,
\(\mathrm{sec}(g)\,\mathrm{sec}(h)=\mathrm{inl}(1)\,\mathrm{sec}(gh)=\mathrm{sec}(gh)\),
so the distinguished section `sectionMap (kubotaCocycle s)` is a homomorphism
(`sectionHom`). Its projection is the identity by definition.

### A section forces the symbol to be trivial

Let \(\sigma\) be a homomorphic section. The proof uses `finite_or_infinite F`.

**Finite fields.** The theorem `MooreSymbol.symbol_eq_one_of_finite` gives
\(s(a,b)=1\) for every \(a,b\in F^\times\).

**Infinite fields.** The theorem
`SplitCoverSteinbergRootData.exists_unit_sq_ne_one_of_infinite` supplies a unit
\(t\) with \(t^2\ne 1\) by choosing an element outside \(\{0,1,-1\}\).
The theorem `SteinbergGroup.isPerfect_of_rankOne` then shows that
`TypeASteinbergGroup 1 F` is perfect. The rank of `typeASteinbergData 1` is
`SteinbergRank.one` by definition (`rfl`), and each root generator is the
commutator
\(x_\alpha(t')=[h_\alpha(t),x_\alpha((t^2-1)^{-1}t')]\).

The projection of `KubotaCover s` is a central extension projection
(`isCentralExtension_projection`). It is surjective
(`projection_surjective`), and its kernel is the image of the coefficients
(`range_inl_eq_ker_projection`), which is central
(`kubotaCover_inl_mem_center`).

The lift `kubotaSteinbergLift s` lies over `typeASteinbergProjection 1 F` by
`projection_comp_kubotaSteinbergLift`. The composite of \(\sigma\) with the
matrix projection lies over that same projection by the section property of
\(\sigma\). Two homomorphisms from a perfect group into a central extension that
lie over the same map are equal
(`Langlands.GroupTheory.IsCentralExtension.hom_eq_of_comp_eq`). Hence
`kubotaSteinbergLift s = σ.comp (typeASteinbergProjection 1 F)`.

Apply both sides to the torus defect
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) at the upper root. The lift sends it to
`inl (kubotaCocycle s) (s a b)⁻¹` (`kubotaSteinbergLift_torusDefect`). The matrix
projection sends it to \(1\) (`typeASteinbergProjection_torusDefect`), so the
composite sends it to \(\sigma(1)=1\). Since `inl` is injective
(`inl_injective`), \(s(a,b)^{-1}=1\), that is \(s(a,b)=1\).

## Sources

- T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
  Japan 19 (1967), formula (2), printed p. 114 (PDF p. 1), and §3, printed
  pp. 119–120 (PDF pp. 6–7), registered as
  `kubota-1967-topological-covering-sl2`. In Kubota's argument for the Hilbert-symbol
  cover over a local field, a splitting function would be invariant under the
  unipotent group. Evaluating the factor set at a Weyl element then forces
  \((-\gamma,\alpha)=1\) for all \(\gamma\) and \(\alpha\).
- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  K₂*, Publ. Math. IHÉS 94 (2001), §11.1, (11.1.4)–(11.1.5), printed pp. 72–73
  (PDF pp. 68–69), registered as `brylinski-deligne-2001-central-extensions`.
  For \(\mathrm{SL}(2)\), the torus cocycle is \(Q(\alpha^\vee)\{a,b\}\) in
  additive \(K_2(F)\). The coefficient map induced by \(s\) sends this value to
  \(s(a,b)^{Q(\alpha^\vee)}\). Thus the value \(s(a,b)^{-1}\) in
  `kubotaSteinbergLift_torusDefect` corresponds to \(Q(\alpha^\vee)=-1\)
  under this map. The same value comes from \(Q(\alpha^\vee)=1\) under the map
  induced by the inverse symbol \((a,b)\mapsto s(a,b)^{-1}\).
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66
  (2016), Chapter 7, proof of Theorem 10, steps (2)–(3), printed p. 50 (PDF
  p. 63), registered as `steinberg-2016-lectures-chevalley-groups`. Choose
  \(a\) with \(c=a^2-1\ne 0\). Then \((h_\alpha(a),x_\alpha(t))=x_\alpha(ct)\), and
  in a central extension a commutator depends only on the classes of its entries.
  The proof above combines these two facts through the Library theorems
  `SteinbergGroup.isPerfect_of_rankOne` and
  `IsCentralExtension.hom_eq_of_comp_eq`.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), Corollary 9.9, printed p. 75 (PDF p. 79), registered as
  `milnor-1971-introduction-algebraic-k-theory`. The corollary gives
  triviality of \(K_2\) of a finite field. The finite-field branch uses
  `MooreSymbol.symbol_eq_one_of_finite`, which proves the corresponding
  result for symbols directly.
