# The trace on a real column and its finite level module

Fix a compact open finite level \(K\) and a bi-invariant finite Haar
measure \(m_f\) with \(m_f(K)=1\).
`AutomorphicTensorFactors.levelProjector_image` considers a finite Hecke
element whose algebraic action on the twisted \(K\)-fixed space is
\(v\mapsto\ell(v)q\), with \(\ell(q)=1\). Its integrated action maps the
automorphic Hilbert summand into the closed real column through \(q\)
and fixes that column pointwise. Tensor contraction gives the image
statement on the algebraic level space. Level averaging with \(m_f\)
and density extend it to the whole summand.

With the same finite Haar normalization, `summandTrace_factorization`
assumes that products of the real test operator with the finite level
operators are trace class. An isometry identifies the real Hilbert
representation with the column and intertwines the norm-one actions.
The theorem proves that the real integral is trace class and that the
trace of each product equals the real trace times the algebraic trace
on the twisted \(K\)-fixed space.

The finite operators lift the whole endomorphism algebra of the nonzero
level module. The real operator commutes with this lift, so the trace
identity for lifted endomorphisms reduces the calculation to the chosen
rank-one projector. The product at that projector has range in the real
column, and its induced operator there is the integrated real test. This
gives the real trace and proves the factorization needed for the spectral
sum in Kottwitz (1992), proof of Lemma 4.2.
