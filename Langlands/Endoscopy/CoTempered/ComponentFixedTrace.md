# Twisted traces on ordinary fixed Weyl cells

This is an internal trace comparison for the single-piece case of
AGIKMS, Appendix B, Proposition B.3.2(2a), with the choice of dual
tracked by the character calculation in §§B.4–B.5.

`FixedWeyl.Filtered` describes an orbit filtration at each stable face.
The fixed quotients have models `F` indexed by an ordinary minimal
representative fixed by the diagram action and the simple intersection
with the inducing subset. Identical pairs of indices use the same model
across faces. `LongestModels` identifies the models on the longest
representative, including their operators, with induction of the natural
transports on stable Levi terms.

For a diagram action and an equivariant identification of the Levi roots
as in `ComponentFixedFaces`, `sum_transfer` first takes traces in each
filtration. Exchanged grades contribute zero. It applies `levi_sum` to
the traces of `F`, then transfers the resulting longest terms to a
single test on the Levi. The factor is the product of the Euler sign and
orientation of the associated cut $p$.

`trace_of_models` compares a realization of the full terminal representation
in degree $|p|+d$ with a target induced from the assigned dual of the
Levi label in degree $d$. It assumes the preceding geometric models,
exact terminal data on both sides, a connected equivalence, and the
Levi support rank and character identities `StableTerms` and `Computes`
with center ranks `Z.levi`. The measure on the connected Levi is also
assumed right invariant. The connected equivalence supplies admissibility.

The proof extends the transferred test to the outside coset and uses it
also for the assigned coefficient. Its computed character, after removing
the fixed center shift, gives the Levi Euler sum with the Levi correction
and the degree sign. The two degree signs cancel against the ambient
terminal sign. By `CenterRanks.transfer` the orientation times the Levi
correction is precisely `Z.correction D D.ε`, the scalar in the resulting
`ComponentFamily.TraceAgreement`. No irreducibility of the target is
needed for this trace identity.
