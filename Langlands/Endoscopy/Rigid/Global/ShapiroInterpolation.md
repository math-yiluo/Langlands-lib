# Interpolating a function on a finite Galois quotient

Kaletha, *Global rigid inner forms*, §3.5, p. 37, identifies geometric
local coefficients with smooth induction. `ShapiroInterpolation` gives
the finite linear algebra of that identification. In the local application
$E/F$ is a finite Galois subextension of $\bar F$, $K=F_v$ and
$L=\overline{F_v}$. The calculation works for any algebraically closed
$L$ with a Galois extension $L/K$ and an embedding $j:E\to L$ over $F$.

Let $B=\operatorname{Gal}(E/F)$ and let $(b_i)_{i\in B}$ be a basis over
$F$. The map `expand` takes $(c_i)$ to the function
$\sigma\mapsto\sum_i c_i j(\sigma b_i)$. All embeddings occur once
among the $j\circ\sigma$, by injectivity and the degree bound. The square
of the determinant of the resulting matrix is the image of the discriminant
of the basis, which is nonzero by separability. Thus `expand_bijective`
allows us to recover `coefficients` from any function on $B$ with values
in $L$.

Suppose $d j(x)=j(\delta(d)x)$ for $d\in\operatorname{Gal}(L/K)$ and
$f(\delta(d)\sigma)=d f(\sigma)$. Applying $d$ to every coefficient of
$f$ gives the same function when evaluated at $\delta(d)\sigma$ as the
original expansion at that argument. Uniqueness makes the coefficients
fixed. The fixed field is $K$, so `existsUnique_expansion` gives a unique
expansion with coefficients from $K$. The tensor corresponding to it in
the local application is $\sum_i b_i\otimes c_i$.
