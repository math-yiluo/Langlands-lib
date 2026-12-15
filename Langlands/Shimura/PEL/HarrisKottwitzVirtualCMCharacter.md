# The CM type in a regular period frame

Let $T$ be a virtual CM model with CM field $M$ and CM type $\Phi$. For an algebraic integer $x$ in $M$, `coordinateAction` is the complex differential of the rational endomorphism associated to $x$, in the coordinates of a complex exponential system. The theorem `coordinateAction_charpoly` gives its characteristic polynomial

$$\prod_{\tau\in\Phi}(X-\tau(x)).$$

On integers the action agrees with the base change of the order action. Conjugation by the chosen coordinates preserves the characteristic polynomial. Base change of the Lie polynomial in the model then gives the displayed product.

Write $k$ for the real algebra homomorphism from $\mathbb C$ to $\mathbb R\otimes_{\mathbb Q}M$ of any regular period frame for this action. For every complex embedding $\tau$ of $M$, `periodSign` evaluates the **conjugated** period at $i$ as

$$\tau_{\mathbb R}(k(-i))=\begin{cases}-i&\tau\in\Phi,\\ i&\tau\notin\Phi.\end{cases}$$

Choose a primitive element and multiply it by a nonzero integer to obtain an integral $x$ separating all embeddings. If $\tau_{\mathbb R}\circ k$ is the identity, the differential of $x$ minus $\tau(x)$ cannot be surjective. In the regular frame, evaluating every vector in its image at $\tau$ gives zero, whereas the vector corresponding to $1$ evaluates to $1$. Hence $\tau(x)$ is an eigenvalue and the characteristic polynomial forces $\tau\in\Phi$. If the composite is complex conjugation, the same argument applies to the conjugate embedding, forcing $\tau\notin\Phi$. These exhaust the real algebra endomorphisms of $\mathbb C$.

This calculation supplies the complex sign in the comparison of polarizations for the regular torus, in the setting of Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §15, pp. 425–429, Lemma 15.2. The coordinate description and the separating-element argument are derived here.
