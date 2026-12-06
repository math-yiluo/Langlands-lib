# Relative cohomology and invariant insertions

Let \(P\) be a Harish-Chandra pair and let \(M\) carry a complex Lie action
\(\pi\) and a group action \(\rho\). An insertion tensor
\(s=\sum_r a_r\otimes b_r\) in \(\mathfrak g\otimes\operatorname{End}(M)\)
acts on a cochain \(f\) by inserting \(a_r\) in the first slot and applying
\(b_r\) to its value, then summing over \(r\).

`subsingleton_cohomology_of_insertionEvaluation` assumes that \(s\) is
infinitesimally invariant under the adjoint and commutator actions and is
fixed by the group action on the two tensor factors. It also assumes that
\(\sum_r b_r\pi(a_r)=c\,1_M\) for a nonzero complex scalar \(c\).
Infinitesimal invariance gives the commutator identity used both to preserve
relative cochains and to cancel terms in the Chevalley–Eilenberg differential.
Group invariance preserves equivariant cochains by conjugation. The cochain
calculation gives \(dH+Hd=c\,1\) in positive degree and \(Hd=c\,1\) in
degree zero. Every closed cochain in positive degree is therefore the
differential of \(c^{-1}Hf\), and every closed degree-zero cochain vanishes.

The calculation extends the insertion argument in `WignerLemma` to
endomorphism-valued tensors. This form is used to compare full enveloping
centre actions in Wigner's lemma, whose cohomological formulation is
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, second edition, I.5.3(ii).
