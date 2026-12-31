# Uniform bounds and diffuse traces of induced actions

`IsUniformOutside.letterMass` is the integral of the absolute value of the
local test defining one standard Hecke operator or its adjoint. It uses the
same tame lift, uniformizer and Haar measure as `uniformLetters`. Applying
`integratedIsometricAction_norm_le` to the action restricted along the local
embedding gives `AdelicUnitaryAction.uniformLetters_le`. For a given cover and
letter the same bound works on every Hilbert space with an adelic unitary action.

`IsUniformOutside.diffuse` treats a countable series of integrals of word
traces. In each integral the word acts on the image of `A` before application
of `B`. Almost everywhere the representation must have dense smooth sections
and the image of `A` must be fixed by the outside subgroup. Under the first
Mezo assumption in rank greater than one, `HasDenseSections.fixed` then gives
the scalar identities on this image. With the uniform norm bound these are
the operator hypotheses in `KPDiffuseWordExpansion.of_interval_series`.

Consequently the expansion is diffuse at any given outside place if the
parameters vary by interval twists at all outside places, the empty-word
composite `B ∘L A` is trace class almost everywhere, and the empty-word
traces are integrable with summable integrals of their absolute values. These
conditions on the twists and the empty word are hypotheses of the theorem.
