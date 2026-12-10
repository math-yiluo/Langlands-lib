# The twisted trace and extension of scalars

The module `Langlands.RingTheory.TwistedHattoriStallingsTrace.ExtensionOfScalars`
proves that extension of scalars, given by its universal property
`Langlands.IsExtensionOfScalars` (module
`Langlands.RingTheory.TwistedHattoriStallingsTrace`), preserves finitely
generated projective modules, that semilinear endomorphisms have a unique base
change, and that the twisted trace is compatible with base change.

## Setting

`B` and `B'` are rings (associative, unital, not necessarily commutative),
`u : B →+* B'` a ring homomorphism, `P` a left `B`-module, `Q` a left
`B'`-module and `ι : P →ₛₗ[u] Q` a `u`-semilinear map with
`IsExtensionOfScalars u ι`: every `u`-semilinear map from `P` to a left
`B'`-module `M` in `Type (max u' w')` (`B' : Type u'`, `Q : Type w'`) factors
uniquely as `g ∘ ι` with `g` `B'`-linear. This is the universal property of
`Q = B' ⊗_B P` with `ι x = 1 ⊗ x`.

## Results

- `IsExtensionOfScalars.exists_form`: a `B`-linear form `f` on `P` extends to
  a `B'`-linear form `f'` on `Q` with `f' (ι x) = u (f x)`. The universal
  property is applied to the `u`-semilinear map `x ↦ u (f x)` into
  `ULift B'` (a copy of `B'` in the universe of the test modules), and the
  result is composed with `ULift.moduleEquiv`.
- `IsExtensionOfScalars.linearMap_ext`: two `B'`-linear endomorphisms `g₁`,
  `g₂` of `Q` that agree on `ι(P)` are equal. Both `g₁` and `g₂`, composed
  with `ULift.moduleEquiv.symm`, factor the `u`-semilinear map
  `x ↦ g₂ (ι x)` into `ULift Q`; the uniqueness part of the universal
  property identifies them.
- `IsExtensionOfScalars.exists_dualFamily`: a finite dual family
  `(x_i, f_i)` of `P` gives a dual family `(ι x_i, f'_i)` of `Q`, where
  `f'_i (ι y) = u (f_i y)`. The endomorphism `q ↦ Σ_i f'_i(q) • ι(x_i)` of `Q`
  agrees with the identity on `ι(P)`, since
  `Σ_i u(f_i y) • ι(x_i) = ι(Σ_i f_i(y) • x_i) = ι(y)`; by `linearMap_ext` it
  is the identity.
- `IsExtensionOfScalars.finite_projective`: if `P` is finitely generated and
  projective, so is `Q`: apply `finite_of_dualFamily` and
  `projective_of_dualFamily` (module
  `Langlands.RingTheory.TwistedHattoriStallingsTrace.DualFamily`) to the dual
  family of `Q` obtained from `FiniteDualFamily.choose B P`.

Now let `θ : B →+* B` and `θ' : B' →+* B'` be ring endomorphisms with
`u (θ b) = θ' (u b)` for all `b`.

- `semilinear_apply_eq_sum_of_dualFamily`: if `(ι x_i, f'_i)` is a dual
  family of `Q`, `φ` is `θ`-semilinear on `P` and `φ'` is `θ'`-semilinear on
  `Q` with `φ' (ι y) = ι (φ y)`, then
  `φ' q = Σ_i θ'(f'_i(q)) • ι(φ(x_i))` (expand `q` in the dual family and use
  the semilinearity of `φ'`).
- `IsExtensionOfScalars.existsUnique_semilinear`: for `P` finitely generated
  projective, every `θ`-semilinear `φ` on `P` has exactly one
  `θ'`-semilinear `φ'` on `Q` with `φ' (ι x) = ι (φ x)`. Existence: with the
  dual family `(ι x_i, f'_i)` from the chosen family of `P`, the map
  `q ↦ Σ_i θ'(f'_i(q)) • ι(φ(x_i))` is `θ'`-semilinear, and on `ι y` it is
  `Σ_i u(θ(f_i y)) • ι(φ(x_i)) = ι(φ(Σ_i f_i(y) • x_i)) = ι(φ y)`; here
  `u ∘ θ = θ' ∘ u` is used. Uniqueness: by the previous item every such `φ'`
  is given by this formula.
- `twistedTrace_eq_map_of_isExtensionOfScalars`: if moreover `Q` carries
  `Module.Finite` and `Module.Projective` instances and
  `φ' (ι x) = ι (φ x)` for all `x`, then
  `twistedTrace φ' = TwistedCocentre.map θ u hu (twistedTrace φ)`. The trace
  of `φ'` is computed with the dual family `(ι x_i, f'_i)`
  (`twistedTraceOfFamily_eq_twistedTrace`); its terms are
  `f'_i(φ'(ι x_i)) = f'_i(ι(φ x_i)) = u(f_i(φ x_i))`, so it is the class of
  `u(Σ_i f_i(φ(x_i)))`, the image under `TwistedCocentre.map` of the class
  defining `twistedTrace φ`.

## Sources

For `θ = id`, the compatibility of the Hattori–Stallings trace with change of
rings: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules); cited without page numbers. The twisted version and the arguments
above are the direct generalization and are the ones implemented.
