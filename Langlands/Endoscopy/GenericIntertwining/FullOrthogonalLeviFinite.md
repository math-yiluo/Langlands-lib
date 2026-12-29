# Finiteness of `P(M)` for a standard Levi subgroup of `O_{2m+2}`

The module `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviFinite` proves that a
standard Levi subgroup of the full orthogonal group `O_{2m+2}` has only finitely many parabolic
decompositions conjugate to standard ones.

## Setting

`G = ClassicalTits.Even.fullPoints m d` is the isometry group of the quadratic form of
discriminant `d` over a p-adic field `F`. Its standard parabolics are
`fullParabolic hf F e` for the standard flags `e : EvenOrthogonal.StandardFlag m d`, where `hf`
is a proof of `FullParabolicStatement`. For a subgroup `M`,
`parabolicsWithLevi std M` (module `LeviChambers`) is the set `P(M)` of pairs `(P, N)` with Levi
factor `M` such that some `g ∈ G` and some standard flag `i` satisfy
`g M_i g⁻¹ = M`, `g P_i g⁻¹ = P`, `g N_i g⁻¹ = N`.

## Main result

`parabolicsWithLevi_fullParabolic_finite hf F L ρ hρ e`: for every standard flag `e`, the set
`parabolicsWithLevi (fun i => fullParabolic hf F i) (fullParabolic hf F e).M` is finite.

The hypotheses include a field `L` of characteristic zero that is an `F`-algebra and contains a
square root `ρ` of `d`. The statement does not mention them; the proof uses them to read group
elements as matrices through the frame `fullFrame m d ρ hρ`.

## Proof

Let `M = M_e`. For each pair `(i, a)` of a standard flag and a signed permutation of `m + 1`
letters, let `T(i, a)` be the set of `Q` for which some `g` with `g P_i g⁻¹ = Q.P` and
`g N_i g⁻¹ = Q.N` is read as `matrix a · read y` for some `y ∈ M_i`.

1. **Each `T(i, a)` has at most one element.** This is the generic lemma
   `Frame.leviParabolic_eq_of_read`, valid for any faithful frame (`Frame.Faithful`: `read` is
   injective and multiplicative). Suppose `g` and `g'` are read as `X · read y` and
   `X · read y'` with `y, y' ∈ D.M`. Then `read (g y⁻¹) = X = read (g' y'⁻¹)`, so
   `g' = g u` with `u = y⁻¹ y' ∈ D.M ⊆ D.P`. Since `u ∈ D.P`, conjugating `D.P` by `u` gives
   `D.P` back. Since `D.P` normalizes `D.N` (the semidirect decomposition), conjugating `D.N` by
   `u` gives `D.N` back. So `g` and `g'` give the same conjugates, and a `LeviParabolic M` is
   determined by its fields `P` and `N`. The frame `fullFrame` is faithful by the first part of
   `ClassicalTits.Even.fullGeometry`.
2. **`P(M)` is covered by the sets `T(i, a)`.** Take `Q ∈ P(M)` with witnesses `i` and `g`.
   Since `g M_i g⁻¹ = M_e` and conjugation preserves `SO_{2m+2}` (`conj_mem_special_iff`: the
   determinant is a class function), `g` carries `M_i ∩ SO_{2m+2}` onto `M_e ∩ SO_{2m+2}`,
   which is `Frame.CarriesConnected` for the frame, whose connected subgroup is
   `special m d`. The classification `ClassicalTits.Even.fullClassifies` then gives a signed
   permutation `a` and `y ∈ M_i ∩ SO_{2m+2}` with `read g = matrix a · read y`, so
   `Q ∈ T(i, a)`.
3. **There are finitely many indices `(i, a)`.**
   - `full_finite_cuts`: a set of cuts is a subset of `{1, …, m}`.
   - `finite_sqrt`: in a field, the square roots of an element are roots of the nonzero
     polynomial `X² - d`.
   - `full_finite_standardFlag`: a standard flag is a set of cuts with an optional square root of
     `d`.
   - `full_finite_signed`: a signed permutation is a permutation together with a sign vector.

   So `P(M)` lies in a finite union of sets with at most one element each.
