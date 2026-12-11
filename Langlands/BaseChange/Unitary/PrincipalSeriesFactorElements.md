# Unitary elements supported on one field factor

Let `D` be an unramified unitary datum of rank parameter `n`: index set `W` with involution
`w ↦ w̄`, fields `B_w`, isomorphisms `c_w : B_w̄ ≃ B_w` and form matrices `J_w`. The unitary
group `D.G` consists of the families `(g_w) ∈ ∏_w GL_n(B_w)` fixed by the twist that sends the
family to the conjugate inverse transposes about the forms, read at the conjugate index. The
module `FrobeniusFactorCoordinates` describes this condition factor by factor, with the form
twist `D.factorFormTwist w` of `GL_n(B_w)`.

This module constructs the unitary elements supported on a single pair of conjugate indices or
on a single fixed index.

* `fixedTwist w`: for a fixed index, the twist of the factor `GL_n(B_w)`, the form twist
  composed with the coefficient automorphism `fixedConj w`.
* `bar_ne_self_of_paired`: a paired index `w` (that is, `w < w̄` for a linear order on `W`) is
  different from `w̄`.
* `pairedPartner w : GL_n(B_w) →* GL_n(B_w̄)`: the inverse form twist followed by `c_w⁻¹`
  applied to the coefficients. `map_pairedPartner` records that applying `c_w` to the
  coefficients of `pairedPartner w a` gives the inverse form twist of `a`.
* `pairedPi w : GL_n(B_w) →* ∏_v GL_n(B_v)`: the family with `a` at `w`,
  `pairedPartner w a` at `w̄` and `1` elsewhere (`pairedPi_self`, `pairedPi_bar`,
  `pairedPi_of_ne`).
* `pairedPi_mem_G`: this family lies in the unitary group, checked on the factor coordinates
  of `FrobeniusFactorCoordinates` (the twist condition at fixed indices is trivially
  satisfied, and at the pair `{w, w̄}` it is the definition of the partner).
* `pairedUnitary w : GL_n(B_w) →* D.G`: the resulting homomorphism;
  `matrixComponent_pairedUnitary` gives its components.
* `fixedPi w`: for a fixed index, the family with `X` at `w` and `1` elsewhere;
  `fixedPi_mem_G` shows that it is unitary when `fixedTwist w X = X`.

These elements are used to embed `GL₂(B_w)` (for a split pair) in the similitude group, in the
module `PrincipalSeriesSplitStep`.
