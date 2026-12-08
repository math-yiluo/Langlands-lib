# The trace on a real column and its finite level module

`AutomorphicTensorFactors.levelProjector_image` considers a finite Hecke
element whose action on the level module is \(v\mapsto\ell(v)q\), with
\(\ell(q)=1\). On the automorphic Hilbert summand its image lies in the
closed real column through \(q\), and it fixes that column pointwise.
Tensor contraction gives the image statement on the algebraic level
space. Level averaging and density extend it to the whole summand.

`summandTrace_factorization` assumes that products of the real test
operator with the finite level operators are trace class. For a real
Hilbert representation identified isometrically with the column, it
proves that the real integral is trace class, and that the trace of
each product equals the real trace times the algebraic trace on the
level module.

The finite operators lift the whole endomorphism algebra of the nonzero
level module. The real operator commutes with this lift, so the trace
identity for lifted endomorphisms reduces the calculation to the chosen
rank-one projector. The product at that projector has range in the real
column, and its induced operator there is the integrated real test. This
gives the real trace and proves the factorization needed for the spectral
sum in Kottwitz (1992), proof of Lemma 4.2.
