# Detecting generators by primitives and Verschiebung

Let $f:B\to A$ be an injective homomorphism of finite-dimensional commutative and cocommutative bialgebras over a perfect field $k$ of prime characteristic $p$. Suppose the augmentation ideal of the convolution dual $D=A^*$ consists of nilpotents. Suppose also that $f(B)$ contains every primitive element of $A$ and that $V_A(f(B))=V_A(A)$ for coordinate Verschiebung $V_A$. Then `dualEquivOfPrimitiveRange` identifies $D$ with $B^*$ by restriction, and `surjective_of_primitive_range` gives surjectivity of $f$.

This criterion combines `localFrobeniusSection` and `primitiveDualCotangentEquiv`. Restriction $g:D\to B^*$ is surjective by linear duality, so the augmentation ideal of $B^*$ is nil too. If $g(\xi)^p=0$, the pairing for $V_A$ implies that $\xi$ kills $V_A(f(B))$. Hence $\xi$ kills $V_A(A)$, giving $\xi^p=0$. The splitting theorem now produces an algebra section $s$ of $g$.

For every $\xi\in D$, the difference $s(g(\xi))-\xi$ vanishes on the image of $f$, in particular on all primitives. It therefore has zero cotangent class by the perfect pairing of the cotangent space with primitives. Consequently the image of $s$ represents all cotangent classes. The generation lemma `adjoin_eq_top_of_cotangent_span` makes $s$ surjective, so $g$ is injective. Dualizing gives the assertion about $f$.
