# Irreducible subrepresentations of a product are quotients of the reversed product

`exists_surjective_reverse_of_injective` proves: let `σ_1, …, σ_r` be irreducible smooth
representations of the blocks of a block shape of `GL_n(F)` and let `π` be an irreducible
smooth representation of `GL_n(F)`. An embedding `π ↪ σ_1 × ⋯ × σ_r` of `π` into the
normalized parabolic induction gives a surjection `σ_r × ⋯ × σ_1 ↠ π` from the normalized
induction over the reversed shape.

The proof takes smooth duals: the embedding gives a surjection of `(σ_1 × ⋯ × σ_r)^~`,
which is `σ̃_1 × ⋯ × σ̃_r`, onto `π̃`. Pulling back along the inverse transpose
`g ↦ ᵗg⁻¹` (`intertwiningComp`) turns the normalized induction from the upper parabolic of
shape `(n_1, …, n_r)` into the normalized induction from the upper parabolic of the reversed
shape, and the theorem of Gelfand and Kazhdan identifies `σ̃_i ∘ ᵗ(·)⁻¹` with `σ_i` and
`π̃ ∘ ᵗ(·)⁻¹` with `π`.

Source: I. M. Gelfand and D. A. Kazhdan, *Representations of the group GL(n, K) where K is
a local field* (1975); I. N. Bernstein and A. V. Zelevinsky, Ann. Sci. ÉNS 10 (1977), for
the dual of a parabolically induced representation. The argument is the one used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.5.
