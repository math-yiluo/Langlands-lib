# Transport of norm-one adelic Lie stabilizers

Let \(G\) be an affine group scheme locally of finite type over a number field \(k\). Let \(K/k\) be a Galois extension and \(X,Y\in\mathfrak g(k)\) conjugate under \(G(K)\). Suppose closed embeddings \(i:T\to G\) and \(j:U\to G\) of commutative group schemes represent the full Lie centralizers of \(X\) and \(Y\).

Write \(S_X\) for the stabilizer of the diagonal image of \(X\) in \(G(\mathbb A_k)^1\). This group is cut out inside \(T(\mathbb A_k)\) by the norms of the characters of **the ambient group** restricted along \(i\). Write \(\Gamma_X\) for the diagonal image of the rational stabilizer. Use the analogous notation for \(Y\).

`AdelicTransportStatement` asserts the existence of a \(k\)-isomorphism \(e:T\to U\) restricting every conjugator over \(K\) in the sense of `TransportsLie`, and a topological group isomorphism \(E:S_X\to S_Y\) such that
\[
  i(t)=x\ \Longrightarrow\ j(e(t))=E(x)
  \quad(t\in T(\mathbb A_k),\ x\in S_X),\qquad
  x\in\Gamma_X\ \Longleftrightarrow\ E(x)\in\Gamma_Y .
\]
The equalities of adelic points use the inclusions in \(G(\mathbb A_k)\).

This is a derived step toward the first orbital expansion of J.-L. Waldspurger, *Le lemme fondamental implique le transfert*, §10.9, pp. 223–224. The norm-one integral there leads to one torus volume for each stable class. The statement identifies the groups and their principal subgroups within one ambient group. It makes no assertion about Haar normalizations, Tamagawa numbers or comparison across inner forms.
