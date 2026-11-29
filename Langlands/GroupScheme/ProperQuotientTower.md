# Properness in towers of fppf group quotients

Module `Langlands.GroupScheme.ProperQuotientTower`. It proves three
properness criteria for group schemes and their fppf quotients. The criteria
are the properness case of Conrad's Lemma 2.1 and the tower step in the proof of
his Lemma 2.4 (Brian Conrad, *A Modern Proof of Chevalley's Theorem on
Algebraic Groups*, J. Ramanujan Math. Soc. 17 (2002), source ID
`conrad-2002-chevalley-algebraic-groups`, manuscript pp.3–4). The statements
here are derived helpers, phrased with the Library's actual kernels and its
represented quotient predicate `RelativeRoot.IsFppfQuotient`. The
implemented proofs are described below.

## `isProper_of_proper_kernel`

Over any base scheme `S`, let `q : G ⟶ Q` be a group-scheme homomorphism whose
underlying scheme morphism is flat, surjective and quasi-compact. If the
structure morphism of the actual kernel `kernel q` is proper, then the
underlying morphism of `q` is proper.

Proof: the published kernel-pair square `KernelPair.isPullback_scheme q`
identifies the base change of `q` along itself with the projection
`G × kernel q → G`. That projection is the base change of the proper
structure morphism of the kernel, so it is proper. Properness descends along
fpqc morphisms (`descendsAlong_isProper_surjective_inf_flat_inf_quasicompact`
in `Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent`), and
`MorphismProperty.of_isPullback_of_descendsAlong` concludes. The argument is
the one of `isFinite_of_finite_kernel`, with properness in place of
finiteness. It is Conrad's Lemma 2.1 for the fppf-local property "proper".

## `isProper_of_tower`

Over any base scheme `S`, take group schemes and homomorphisms

- `iL : L ⟶ G` whose underlying morphism over `S` is monic, and `j : H ⟶ L`;
- `qL : G ⟶ Q` with `IsFppfQuotient (range iL) qL`;
- `qH : G ⟶ RH` with `IsFppfQuotient (range (j ≫ iL)) qH`, with `qH`
  quasi-compact;
- `r : L ⟶ R` with `IsFppfQuotient (range j) r`, with `r` quasi-compact.

Assume that `RH` is separated, locally of finite type and quasi-compact over
`S`, and that `Q` and `R` are proper over `S`. Then `RH` is proper over `S`.
In words: if `G/L` and `L/H` are proper, so is `G/H`.

Proof.

1. Every point of the kernel of `qH` lies in `range (j ≫ iL)`, hence in
   `range iL`, which is the kernel range of `qL`. So `kernelι qH ≫ qL = 0`,
   and fpqc homomorphism descent (`FpqcHomDescent.hom`) gives
   `π : RH ⟶ Q` with `qH ≫ π = qL`.
2. `π` is flat by `flat_of_surjective_flat_comp`, since `qH` is flat and
   surjective and `qH ≫ π = qL` is flat. It is surjective because `qL` is,
   and quasi-compact because `RH` is quasi-compact and `Q` is separated.
3. `FactoredKernel.map qL qH π` is a surjective map from the kernel of `qL`
   to the kernel of `π`, being a base change of `qH`. The kernel of `qL`
   is isomorphic to `L` (`isoOfIsRepresentedBy`, from equality of range
   functors). This gives a surjective homomorphism `t : L ⟶ kernel π` whose
   composite with the kernel inclusion is `iL ≫ qH`.
4. The kernel of `r` lies in `range j`, and `j ≫ iL ≫ qH = 0`; so the kernel
   of `r` is killed by `t`, and descent gives `σ : R ⟶ kernel π` with
   `r ≫ σ = t`. Hence `σ` is surjective. Its composite with the structure
   morphism of `kernel π` is the proper structure morphism of `R`, so
   `UniversallyClosed.of_comp_surjective` makes `kernel π` universally closed
   over `S`. The kernel is a closed subscheme of `RH` (the target `Q` is
   separated), hence separated and locally of finite type over `S`, so it
   is proper.
5. `isProper_of_proper_kernel π` makes `π` proper, and the structure
   morphism of `RH` is `π` followed by the proper structure morphism of `Q`.

Conrad's proof of Lemma 2.4 argues the same way for `G/Γ → G/H`: the map is
fppf with kernel `H/Γ` proper over `k`, so it is proper by Lemma 2.1. The
present proof does not identify `kernel π` with a quotient of `L`. It only
uses that this kernel receives a surjection from the proper scheme `R`.

## `isProper_of_quotient_top`

Over a field `k`, let `q : G ⟶ Q` satisfy
`IsFppfQuotient (range (𝟙 G)) q`, and let `Q` be separated and locally of
finite type over `k`. Then `Q` is proper over `k`.

Proof: `𝟙 G` lies in the kernel range of `q`, so `q` is the constant
homomorphism `toUnit ≫ η`. Since `q` is surjective, the unit section of `Q`
is surjective. Its composite with the structure morphism of `Q` is the
identity of `Spec k`, so `UniversallyClosed.of_comp_surjective` makes the
structure morphism of `Q` universally closed, and therefore proper.
