# Lifting sections across the dual-number augmentation

The map `dualNumberReduction k` is the ring augmentation
\(A = k[\varepsilon]/(\varepsilon^2) \to k\). Let \(X\) be smooth and proper
over \(\operatorname{Spec} A\), let \(i\colon X_0 \to X\) be its special
fibre, and let \(L\) be a line bundle on \(X\).
If \(H^n(X_0, i^*L)=0\) for every \(n>0\), then
`surjective_pullbackSection_dualNumber` proves that every global section
of \(i^*L\) is the restriction of a global section of \(L\).

Every map from the dual numbers to a field factors through the
augmentation, since the square-zero summand maps to zero. Flat field
extension of the special fibre preserves the cohomology dimensions and
vanishing of \(i^*L\). The geometric-fibre criterion for cohomology and
base change therefore makes the canonical map
\(k \otimes_A \Gamma(X,L) \to \Gamma(X_0,i^*L)\) an isomorphism.
Since the augmentation is surjective, every element of the scalar
extension has the form \(1 \otimes s\) for \(s \in \Gamma(X,L)\). The
base-change map sends this tensor to the restriction of \(s\).
