# Invertibility on the ordered image

For a profinite group $G$ and a `Pair ι`, write $P=e_U$, $Q=e_V$.
The $L$-endomorphism of $R N=P Q N$ induced by $P Q$ is invertible,
naturally in every smooth complex representation $N$ (`Pair.resAut`). This
is the image consequence of the normalization phenomenon in
Crisp–Meir–Onn, Proposition 2.13, and in the setting of Dat, Proposition
2.2. The conclusion here concerns the image alone. It makes no assertion
about a central distribution on the Levi.

Indeed if $x$ belongs to $P Q N$, then $P x=x$, so $Q x$ belongs to
$Q P N$. Thus $P Q x=0$ implies $Q x=0$ and then $x=0$ by two applications
of `avg_injective_on_product`, in opposite orders. This proves injectivity,
hence surjectivity for finite-dimensional $N$. Each vector of a smooth $N$
lies in the finite-dimensional span of its orbit by compactness. Applying
this to a preimage under $P Q$ and using naturality proves surjectivity on
all objects. The general form `surjective_res_of_finite` works for any
natural transformation to restriction. Applying the equivariant equivalence
construction to the bijections gives the natural automorphism.
