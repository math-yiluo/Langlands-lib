# Constant sections and components of the closed fibre

`Langlands.Ngo.Local.CentralReductionStatement` is a base change
lemma for the use of the centre in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.9, especially Proposition 3.9.7. It converts the
geometric component surjectivity in `KostantCentralizerComponentsStatement`
into a statement about reductions of integral sections.

Let \(C\) be a scheme over an algebraically closed field \(K\), with
structure map \(p\). Let \(a:\operatorname{Spec} R\to C\) be a family
whose restriction along \(R\to K\) is a \(K\)-point \(b\) of \(C\).
Let \(Z/K\) be a group scheme locally of finite type, \(J/C\) a group
scheme with \(a^*J\) smooth affine, and \(z:p^*Z\to J\) a homomorphism.
Suppose \(b^*z\) induces a surjection on the connected components of
the underlying schemes.

`constantSection` sends a \(K\)-point of \(Z\) to the corresponding
constant section, pulled to \(C\) and then to \(\operatorname{Spec}R\),
followed by \(a^*z\). The composite with `reductionComponent` surjects
onto the quotient of rational points of the special fibre by the points
of its identity component. In particular every integral section of
\(a^*J\) has the same reduction component as one of these constant
sections. The formulation allows a disconnected or non-smooth \(Z\).

In the local Picard application \(R=K[[t]]\), \(Z\) is the full centre,
and \(J\) is the regular centralizer on the characteristic base. The
section here uses the actual pullbacks, so the component hypothesis
refers directly to the geometric fibre of the original family at \(b\).
