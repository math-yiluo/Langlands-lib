# Intertwining the changes of character on Cartans

`LieKernel.cartan_intertwine` gives the linear algebra behind moving a regular chart. Let `e` identify two Cartans isometrically for each of two pairs of forms. Suppose `τ` and `τS` realize the corresponding changes of bicharacters. For a Cartan vector `v` such that `τ v` and `τS (e v)` lie in the respective Cartans, the conclusion is `e (τ v) = τS (e v)` on underlying vectors, assuming regularity of the target point.

Pair their difference with any target Cartan vector. Use surjectivity of `e`, both isometries and the two bicharacter identities. The original additive character has value 1 on the resulting pairing, and the same holds after multiplying the test vector by any scalar. Nontriviality of the character forces the pairing itself to vanish. `OrbitMeasuresProof.restrict_nondegenerate` for the target Cartan now forces the difference to vanish. The scalar argument avoids assuming injectivity of the additive character.
