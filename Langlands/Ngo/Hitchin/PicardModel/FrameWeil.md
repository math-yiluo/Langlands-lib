# Smooth surjective schemes of sections

The frame construction over a finite locally free marking uses a scheme
of sections of a smooth affine surjection. This module adapts the local
Weil restriction argument of `Langlands.Ngo.Hitchin.UnitTorsorsProof`.
Its surjectivity and gluing steps work with any smooth affine surjection
in place of the multiplicative torsor.

Over an affine test, the finite flat morphism of locally finite
presentation is given by a finite projective algebra. Use the affine
Weil restriction of the pulled-back scheme. Over an algebraically closed
field the finite fibre is Artinian. Each residue field of its reduction
is algebraically closed by integrality. Surjectivity and smoothness give
a point over each residue field, and the Artinian lifting theorem
supplies a point over the finite fibre. This gives surjectivity of the
affine Weil restriction. Its smoothness and representability follow from
the affine Weil restriction lemmas.

The restricted presheaf is an fppf sheaf and hence a Zariski sheaf.
The affine models glue to `FrameWeil.model`. Evaluating the representing
equivalence at the identity gives `FrameWeil.eval`. Naturality of that
equivalence gives the factorization of any section in `FrameWeil.factor`.
