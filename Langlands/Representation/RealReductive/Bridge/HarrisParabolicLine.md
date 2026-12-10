# Split parts of corank at most one

Module `Langlands.Representation.RealReductive.Bridge.HarrisParabolicLine`.

Basic representations `π_{δ,ν}` of the Harris similitude group have continuous parameters `ν`
on the split part `𝔞` of a parabolic pair. For this group `𝔞` exceeds the central split Lie
algebra `𝔞_G` by at most one dimension: the group is a unitary similitude group of signature
`(n - 1, 1)` at one real place and of definite signature at the others. Hence the parameters that matter for temperedness move along at most one line, which
is what makes the basic trace families of `HarrisCommonBasicTraceExpansionStatement`
one-dimensional. The content is internal to the Library.

## General results

For a linear real reductive group `R` and a parabolic pair `P`:

- `RealReductiveGroup.traceForm_self_pos`: the trace form is positive on nonzero `†`-fixed
  vectors, by positivity of the involution `†`.
- `ParabolicPair.traceFormDual Y`: the linear functional `H ↦ traceForm H Y` on the split part.
- `ParabolicPair.orthogonal_eq_zero_or_line`: if
  `finrank 𝔞 - finrank 𝔞_G ≤ 1`, then the vectors of `𝔞` orthogonal to `𝔞_G` for the trace
  form are either all zero, or the multiples `u H • H₁` of one such vector `H₁`, for a real
  linear functional `u` on `𝔞` with `u H₁ = 1` that vanishes on `𝔞_G`. Proof: positivity of the
  trace form on `𝔞` (whose elements are `†`-fixed) makes the orthogonal complement of `𝔞_G`
  in `𝔞` a complement of dimension at most one.
- `ParabolicPair.line_apply_of_orthogonal`: with `u` and `H₁` as above, put
  `ν₀ := ν - ν(H₁) • u`. Then `ν = ν₀ + ν(H₁) • u`, `ν₀` agrees with `ν` on `𝔞_G` and vanishes
  at `H₁`, and on the orthogonal vectors `H` the parameter `ν₀ + s • u` takes the value
  `u(H) s`; in particular its real part vanishes there for imaginary `s`.

## The Harris similitude group

- `harrisSimilitude_finrank_sub_le_one_of_commute`: a subspace of `𝔭` (the `-1`-eigenspace of
  the Cartan involution in the Lie algebra of `harrisSimilitude D C`) whose elements commute
  exceeds the central split Lie algebra by at most one dimension. The proof follows the
  argument of `harrisSimilitudeSplitRankOne`, which uses of the θ-stable Cartan subalgebra only
  that its part in `𝔭` is a commuting subspace of `𝔭`. Remove from each element its central
  scalar part (half its similitude factor); at a real place `τ` the result is a Hermitian matrix
  `Y` with `Y + J Y J = 0`, where `J` is the signature matrix of the place. Let `f` send an
  element to this matrix at the distinguished place, of signature `(n - 1, 1)`. The image of `f`
  consists of commuting such matrices and has dimension at most one
  (`finrank_le_one_of_commuting_signature`, using `C.rank_gt_one`). On the kernel of `f` the
  matrices also vanish at the definite places (`matrix_eq_zero_of_definite_signature`), so the
  elements of the kernel are central scalars and lie in the central split Lie algebra. Rank and
  nullity of `f` give the bound.
- `harrisSimilitude_finrank_splitPart_le`: the split part of every parabolic pair of the Harris
  similitude group exceeds the central split Lie algebra by at most one dimension. The split
  part lies in `𝔭` (`P.dagger_eq`) and is commutative, so the previous item applies.
