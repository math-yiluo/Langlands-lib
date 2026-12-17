# The regular geometric side at an unramified Harris chart

`cmHarrisTowerFixedHeckeGaloisTrace_regularGeometricSide_atChart` proves the
alternating Hecke–Frobenius trace identity for a fixed chart. It takes the
integral model comparisons, the Lefschetz identity, the regular triple count
and the regular count–test comparison as inputs. The level is the product of
the given hyperspecial factor and a prime-to-`p` factor, and its smallness is
witnessed away from `p`. The Hecke support is regular at the specified
auxiliary place and lies in the level at `p`.

The proof factors the given small level, normalizes the base, extension and
prime-to-`p` Haar measures, and constructs the geometric family for the
finite convolution and real packet average. It transports the regular
centralizer measures in both the triple count and geometric family from
common stable-class reference measures. It then applies
`cmHarrisTowerFixedHeckeGaloisTrace_eq_regularGeometricSide`.
`countReflexExponent_eq` identifies the count exponent with the input exponent.
`harrisPlace_conjugatedBase` identifies the conjugate of the count place with
the place defined by the original complex-to-`p`-adic embedding.

This is the fixed-chart assembly of Kottwitz's count and comparison
in *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §§4–5, printed pp. 658–663,
`kottwitz-1992-lambda-adic-simple-shimura`.
