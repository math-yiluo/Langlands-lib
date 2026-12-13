# Weight and change of variable for Artin–Hasse coordinates

Fix a prime $p$, a commutative ring $R$ and a ring map $a\colon\mathbb Z_p\to R$.
These are consequences of the recursion in `ArtinHasseProjection`. They do
not require the power series to have constant term one.

For a list $L$ of indices, `term f L` is the product of the corresponding
coefficients of $f$. `Langlands.ArtinHasse.Combination f g b n x y` means
that $x,y$ are obtained by evaluating the same linear combination of terms
on $f,g$. All indices in a term must be positive and at most $b$, and their
sum must be $n$. Concatenating lists proves that multiplication adds weights.
The convolution formula then gives the same rule for coefficients of a product
of series whose individual coefficients have the prescribed weights.

`approx_combination` applies this rule to the successive approximations.
Each new factor at degree $d$ has zero coefficients outside multiples of $d$.
At $kd$ the coefficient is a scalar times the $k$th power of a weight $d$
expression. Thus `coord_combination` gives weight $n$ for the coordinate
at any positive degree $n$.

This also proves the following consequences.

* Equality of all relevant terms implies equality of coordinates (`coord_congr`).
  Rescaling the variable by $r$ multiplies the coordinate by $r^n$ (`coord_rescale`).
* If all positive coefficients through $n$ belong to an ideal, the coordinate
  does too (`coord_mem`). Its difference from the original coefficient comes
  from the approximation through $n-1$, so only lists of length at least two
  are relevant when testing this difference for ideal membership (`coord_sub_mem`).
* Under substitution of $X^d$ for $X$, with $d>0$, the coordinate at $dn$
  equals the old coordinate at $n$ (`coord_expand`). This follows separately
  by induction on the cutoff, since corrections away from multiples of $d$
  are trivial and all other corrections agree after substitution.
