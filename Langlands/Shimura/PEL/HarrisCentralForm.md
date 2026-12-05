# Central representatives of locally standard Harris forms

At a real embedding of the fixed field, evaluate the relative reduced
norm in a complex embedding above that place. A real factorization
makes the resulting determinant the norm square of a nonzero complex
number. The descended reduced norm is therefore totally positive.

`harrisCentralForm` constructs an actual form from a totally positive
central unit whose finite-adelic class is a rational idele times a
quadratic norm. The real factors are square roots in the product of
the real embeddings of the fixed field. The finite factors use the
canonical inclusion of the finite-adelic center in the original
algebra.

In odd degree, taking the reduced norm of the finite factorization
of a form contributes the \(n\)-th power of its similitude multiplier.
Write \(n=2k+1\) and absorb the \(2k\) power into the quadratic norm.
The descended norm is then a scalar of the type used by
`harrisCentralForm`.

The central correction is from R. E. Kottwitz, *Points on some Shimura
varieties over finite fields* (1992), §§7–8, printed pp. 393–394 and
398–400. The comparison uses full finite-adelic coefficients.
