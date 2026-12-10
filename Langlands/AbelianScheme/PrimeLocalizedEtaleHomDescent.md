# Étale descent of prime-local abelian-scheme homomorphisms

`descendPrimeLocalizedEtaleHom` descends a compatible family of
prime-local abelian-scheme homomorphisms over a finite étale covering
family with locally Noetherian members. Compatibility is the square
identity on every connected locally Noetherian common test, using
`baseChangeSquareIso` for both abelian schemes. The prime-localization
inverts the positive integers coprime to the fixed prime \(p\).

The product of one denominator per cover member clears all the
prime-local maps. Localization of actual Hom is injective, so the
cleared maps satisfy the actual square identity. `point_eq_of_square`
then verifies compatibility for étale group-scheme Hom descent. The
actual descended map is divided by the common denominator in the
localized Hom group. The result pulls back to the original maps by
`baseChangeHomP_descendPrimeLocalizedEtaleHom`.

`eq_of_baseChangeHomP_family_eq` detects equality on an arbitrary étale
covering family. It clears a denominator for the difference and uses
faithfulness of actual Hom restriction.
