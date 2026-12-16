# The linear presentation of a twisted scheme

`WeightedTwistStatement` gives the general tensor construction underlying
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §4.2.3, p. 58, and Lemma 4.7.2, pp. 64–65. The proof of the lemma
uses the powers of the twisting line that appear after splitting the
characteristic scheme. The statement isolates how these powers arise from
homogeneous coordinates before choosing a splitting cover.

Let `C` be a scheme over `Y` with dilation `δ`. Suppose a weighted
linearization presents it by finitely many locally free modules `E i` of
constant ranks and positive weights `w i`. For any line bundle `D` on `Y`
and any representing scheme `T` for the scalar twist, the assertion is that
there exists a natural identification on test schemes of points of `T.bundle`
with families of global sections of the pulled-back modules

\[
E_i \otimes D^{\otimes w_i}.
\]

The compatibility condition fixes that identification in every frame. After
contracting the line factors with the frame, the sections must be exactly the
coordinates of the corresponding point of `C`. In particular one can use the
scheme `twistedBundle δ D` by taking `T` to be `scalarTwist δ D`. Existence of
homogeneous coordinates for a particular quasi-split group is a separate input.
