# Completing a twist and its specified coordinates

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, pp. 100–101,
compares the completed global form with local forms and arranges that the
isomorphisms carry the specified maximal tori. `AdjointTwistCompletionStatement`
is the scalar extension step for the global form, before comparison with a
second local form.

Let $F$ be a number field. Choose embeddings of its algebraic closure into
algebraic closures of the completions, and let $v$ be any finite or infinite
place. Let $q:G\to A$ be an adjoint quotient and let $H$ be connected
reductive over $F$. Suppose $e:H_{\bar F}\to G_{\bar F}$ is an isomorphism
realizing the twist by an $A(\bar F)$-valued Galois cocycle $a$ in the
convention of `IsAdjointTwist`.

* `completionCocycle` takes $\sigma\in\mathrm{Gal}(\bar F_v/F_v)$ to
  the extension of $a_{\operatorname{decomp}_v(\sigma)}$ to an actual point
  of $A_{F_v}$ over $\bar F_v$. Local constancy is preserved.
* `completionChart` takes $e^{-1}$ as a family on schemes over $\bar F$,
  applies `Rigid.Global.completedIso` along the chosen embedding, recovers
  the isomorphism over $\bar F_v$ and inverts it. The base change of $q$ is
  an adjoint quotient and this chart realizes the twist by `completionCocycle`.
* For any group scheme $T$ over $F$ and morphisms $i:T\to G$, $j:T\to H$
  with $e j_{\bar F}=i_{\bar F}$, the completed chart carries the base
  change of $j$ to that of $i$ as morphisms over $\bar F_v$.

The twisting identity follows by lifting each adjoint point over the
algebraic closure, applying `TwistDiscrepancy.completed` to conjugation
by that lift, and projecting the lift through the base change of $q$.
The last assertion is functoriality on all test schemes. These scalar
extension operations do not use global stabilization.
