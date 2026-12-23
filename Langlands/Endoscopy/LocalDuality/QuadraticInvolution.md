# Cocharacter evaluation at −1 for a quadratic norm-one torus

Let \(E/F\) be quadratic in characteristic zero, \(K\) a separable closure of \(F\), and \(\tau:E\to K\) an embedding over \(F\). For \(T=\ker(N_{E/F})\), `normOneCoordinate` is the composite of \(T(K)\to(\operatorname{Res}_{E/F}\mathbf G_m)(K)\) with projection to the \(\tau\)-coordinate after splitting. The two coordinates multiply to one, so `splitWeilPoint_ext` and injectivity of the inclusion show that this coordinate is injective.

Write \(n_\tau\) for the [embedding coordinate on cocharacters](QuadraticKappa.md). The point of `normOneCoordinate_neg_one` is the identification
\[
 \operatorname{pr}_\tau(x(-1))=(-1)^{n_\tau(x)}
\]
with \(x(-1)\) formed by tensor evaluation on the geometric coefficient points. This is the elementary order-two calculation behind the sign in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Examples 3.14 and 3.37 (pp. 65 and 74).

For the generator \(x_0=n_\tau^{-1}(1)\), evaluation is a bijection \(K^\times\to T(K)\) by `cocharacterEvalHom_bijective` for split tori of rank one. Its composite with the coordinate is an injective endomorphism of \(K^\times\). It sends \(-1\) to the unique nonidentity element squaring to one. Additivity in the cocharacter and \(x=n_\tau(x)x_0\) give the formula for all \(x\).
