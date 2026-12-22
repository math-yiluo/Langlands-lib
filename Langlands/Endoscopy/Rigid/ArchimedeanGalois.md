# Galois groups and Brauer groups of archimedean fields

`Langlands/Endoscopy/Rigid/ArchimedeanGalois.lean`, namespaces
`Langlands.Endoscopy.Rigid.ArchimedeanGalois` and `Langlands.Endoscopy.Rigid.IsLocalInvariant`.

Throughout, `F` and `K` are fields in one universe with `[Algebra F K] [IsSepClosure F K]`, so
`K` is a separable closure of `F`, and `Γ = K ≃ₐ[F] K` carries the Krull topology. The file
supplies the archimedean facts used with the local invariants of
`Langlands.Endoscopy.Rigid.IsLocalInvariant` (file `Langlands/Endoscopy/Rigid/Gerbe.lean`). For
`F ≅ ℝ` or `F ≅ ℂ`, `IsLocalInvariant.archimedean` takes the invariant of a class in
`H²(Γ, Kˣ)` to be `0` for the zero class and `1/2` for every other class.

## Mathematical content

These are the classical facts `Gal(ℂ/ℝ) = {1, complex conjugation}` and
`H²(Gal(ℂ/ℝ), ℂˣ) ≅ Ĥ⁰(Gal(ℂ/ℝ), ℂˣ) = ℝˣ / ℝ_{>0} ≅ ℤ/2` (periodicity of the cohomology of
cyclic groups), transported to an abstract field `F` isomorphic to `ℝ` and an abstract separable
closure `K`.

**Fields isomorphic to `ℂ`.**
- `isAlgClosed_of_complex (e : F ≃+* ℂ) : IsAlgClosed F`.
- `eq_one_of_complex (e : F ≃+* ℂ) (σ : K ≃ₐ[F] K) : σ = 1`: the Galois group is trivial.
- `finite_of_complex (e : F ≃+* ℂ) : Finite (K ≃ₐ[F] K)`.

**Fields isomorphic to `ℝ`.** Fix `e : F ≃+* ℝ`.
- `complexAlgebra e : Algebra F ℂ` is `ℂ` as an `F`-algebra through `e`.
- `isAlgClosed_of_real e : IsAlgClosed K`. The field `F` has characteristic zero, so the
  separably closed field `K` is perfect and hence algebraically closed.
- `toComplex e : K →+* ℂ` is an `F`-embedding into `ℂ`. It extends `e`
  (`toComplex_algebraMap e x : toComplex e (algebraMap F K x) = (e x : ℂ)`) and is onto
  (`toComplex_surjective`). `complexEquiv e : K ≃+* ℂ` is the resulting isomorphism
  (`complexEquiv_apply`).
- `toComplex_comp_eq e σ`: every `σ ∈ Γ` becomes the identity or complex conjugation in `ℂ`.
- `conj e : K ≃ₐ[F] K` is complex conjugation transported to `K`, with
  `toComplex_conj e x : toComplex e (conj e x) = starRingEnd ℂ (toComplex e x)`.
- `conj_ne_one e : conj e ≠ 1`, `eq_one_or_eq_conj e σ : σ = 1 ∨ σ = conj e`, and
  `conj_mul_self e : conj e * conj e = 1`. So `Γ = {1, conj e}` has order two.
- `finite_of_real e : Finite (K ≃ₐ[F] K)`.
- `conj_apply_of_pow_eq_one e (hk : 0 < k) (hζ : ζ ^ k = 1) : conj e ζ = ζ⁻¹`: the conjugation
  inverts roots of unity.
- `mul_conj_ne_neg_one e x : x * conj e x ≠ -1`: `-1` is not a norm.
- `exists_mul_conj_iff e x hx`: a unit `x` fixed by `conj e` is a norm `m · conj e m` exactly when
  `0 < (toComplex e x).re`.

**Both cases.** For `hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)`:
- `finite_of_archimedean hF : Finite (K ≃ₐ[F] K)`.
- `discreteTopology_of_archimedean hF : DiscreteTopology (K ≃ₐ[F] K)`.

**The Brauer group `H²(Γ, Kˣ)`.** Here `unitsModule F K` is `Kˣ` written additively with its
Galois action, and `cocycles`, `cohomologyπ` are the Library's continuous inhomogeneous cocycles
and the projection to cohomology (`Langlands.ProfiniteCohomology`).
- `cocycleValue e z : ℂ` is the image under `toComplex e` of `z(c, c) · z(1, 1)` for a
  `2`-cocycle `z` of `Kˣ`, where `c = conj e`. It is multiplicative in `z` (`cocycleValue_add`),
  nonzero (`cocycleValue_ne_zero`) and real (`cocycleValue_im`), because `z(c, c) · z(1, 1)` is
  fixed by `c` (`conj_cocycleValue_unit`).
- `cohomologyπ_eq_zero_iff e z : cohomologyπ (unitsModule F K) 2 z = 0 ↔ 0 < (cocycleValue e z).re`.
- `subsingleton_of_complex (e : F ≃+* ℂ) : Subsingleton (cohomology (unitsModule F K) 2)`.
- `archimedeanInvariant_cohomologyπ e z`: the invariant of `IsLocalInvariant.archimedean`
  (the function `y ↦ if y = 0 then 0 else rationalClass (1/2)`), evaluated at the class of `z`,
  is the Library's `Langlands.ClassFieldTheory.Global.Reciprocity.signClass (cocycleValue e z)`.

**Local invariants are additive and injective.** In namespace `Langlands.Endoscopy.Rigid`, for
`hinv : IsLocalInvariant F K inv`:
- `IsLocalInvariant.map_add hinv x y : inv (x + y) = inv x + inv y`.
- `IsLocalInvariant.toAddMonoidHom hinv : cohomology (unitsModule F K) 2 →+ RationalModIntegers`
  is `inv` as a homomorphism (`toAddMonoidHom_apply`, which holds by `rfl`).
- `IsLocalInvariant.eq_zero_iff hinv x : inv x = 0 ↔ x = 0`.
- `IsLocalInvariant.injective hinv : Function.Injective inv`. For `F ≅ ℝ` or `ℂ` this says that
  `H²(Γ, Kˣ)` has at most two elements.

## Outline of the proofs

The proofs follow the Library's treatment of the closure of a completion at an infinite place in
`Langlands/GaloisCohomology/Global/BrauerSequence/RealComparison.lean` (`closureToComplex`,
`closureConj`, `exists_mul_closureConj_iff`, `realInvariant_cohomologyπ`) and
`Langlands/GaloisCohomology/Global/BrauerSequence/Existence.lean` (`realInvariant_add`).

- `isAlgClosed_of_complex`: an irreducible polynomial over `F`, mapped by `e`, has a complex root
  (`Complex.exists_root`). Its preimage under `e` is a root, and `IsAlgClosed.of_exists_root`
  applies. `eq_one_of_complex`: over an algebraically closed `F`, the separable extension `K` is
  `F` itself (`IsSepClosed.algebraMap_surjective`), and `σ` fixes `F`.
- `toComplex e` is `IsAlgClosed.lift`, which needs `K/F` algebraic. Its image contains `ℝ`
  (through `e`) and a square root of `-1` (the image of a square root of `-1` in the algebraically
  closed `K` is `±i`), so it is onto.
- `toComplex_comp_eq`: conjugating `σ` by `complexEquiv e` gives an `ℝ`-algebra endomorphism of
  `ℂ`, which is the identity or the conjugation (`Complex.real_algHom_eq_id_or_conj`).
  `eq_one_or_eq_conj` and `conj_ne_one` follow (`conj e` moves a preimage of `i`), and
  `finite_of_real` is an injection into `Bool`.
- `discreteTopology_of_archimedean`: a finite group with the Hausdorff Krull topology is discrete.
- `conj_apply_of_pow_eq_one`: a root of unity in `ℂ` has absolute value `1`, so
  `z · conj z = |z|² = 1`. `mul_conj_ne_neg_one`: `z · conj z = |z|² ≥ 0`.
- `exists_mul_conj_iff`: norms map to `|m|² > 0`. Conversely, a positive real number is
  `s · conj s` for `s` its real square root.
- `cohomologyπ_eq_zero_iff` combines the Library's criterion for groups of order two,
  `cohomologyπ_two_eq_zero_iff_of_orderTwo` (the class of `z` vanishes exactly when
  `z(c, c) + z(1, 1)` is a norm `m + c·m`, written additively), with `exists_mul_conj_iff`.
  `subsingleton_of_complex` uses `cohomologyπ_two_eq_zero_of_forall_eq_one`.
- `archimedeanInvariant_cohomologyπ`: by `cohomologyπ_eq_zero_iff`, the class vanishes exactly
  when the nonzero real number `cocycleValue e z` is positive, and `signClass` is `1/2` exactly at
  negative real parts.
- `IsLocalInvariant.map_add`: in the nonarchimedean case `inv` is the additive equivalence
  `Langlands.GaloisCohomology.Local.invariant`. For `F ≅ ℝ` it is the sign class of
  `cocycleValue`, which is multiplicative (`cocycleValue_add`). The Library's
  `Reciprocity.signClass_mul` then gives additivity. For `F ≅ ℂ` the group is zero.
  `eq_zero_iff`: the archimedean invariant of a nonzero class is `1/2 ≠ 0`
  (`Langlands.ClassFieldTheory.Global.rationalClass_half_ne_zero`), and the nonarchimedean one is
  an equivalence. `injective` follows from additivity and `eq_zero_iff`.

## References

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008:
  Chapter I for the cohomology of cyclic groups and Chapter VII for local class field theory.
- T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3: the
  local invariants used with the finite levels `u_{E/F,n}`.
