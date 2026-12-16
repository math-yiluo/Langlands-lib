# Hartogs extension from a flat affine source

Let \(S\) be an integral locally noetherian affine scheme with integrally
closed coordinate ring. Let \(U\subseteq S\) be open and assume that the
local ring at each point outside \(U\) has Krull dimension at least two.

`FlatHartogsStatement` asserts that \(U\to S\) is schematically dominant
and induces an isomorphism of global sections. If \(X\) and \(Y\) are
affine schemes over \(S\) and \(X\to S\) is flat, then restriction gives a
bijection
\[
  \operatorname{Hom}_S(X,Y)\ \longrightarrow\
  \operatorname{Hom}_U(X_U,Y_U).
\]
There is no integrality hypothesis on \(X\).

The statement isolates the extension argument for the morphism of
centralizers in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.1, Lemma 2.1.1, p. 30. The codimension bound belongs to the Lie
algebra in that application. Passing global functions through flat base
change allows the source group scheme to have disconnected fibres.
