# Hecke words on the Borel line

`BorelLineWords` asks for one family of local parameter pairs outside a finite set of places. Each pair varies on a unitary line, and the twisted inducing vector satisfies `HasOutsideType` for these parameters. Every left finite adelic test invariant on the left by the outside spherical subgroups admits a family of adelic tests indexed by words. They realize the section action and multiply the convolution of each Eisenstein series on the line by the corresponding word value.

`borelLineWords` constructs this family for GL₂ from square integrable induced Levi eigenforms and their convolved standard expansions. It assumes the common maximal Iwasawa compact and a closed matrix representation. The choices of local parameters precede the choice of initial test.

This is an internal application of `exists_outsideParameters` and `exists_lineWordTests`. First `outsideParameters_at_empty` identifies any standard index with empty root set with the singleton block index. Apply this at the family index of `borelTruncationIndex`, then use continuity of the square integrable induced forms and the resulting local Borel laws to obtain the two word identities.
