# Jet evaluation on the twisted characteristic base

`Langlands.Ngo.toralTwistJetInterpolation` proves
`ToralTwistJetInterpolationStatement` by applying the two jet theorems
for linear families in the coordinates given by `toralTwistLinearization`.
The interpolation assertion is the restriction step in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), proof of Proposition 5.7.2, p. 103. The second assertion gives a
flat morphism realizing this evaluation whenever the section functor is
represented by a scheme.

## The two twists

The outer torsor determines the characteristic scheme over the curve
(Ngô §1.3.3, p. 11). Fix the dilation `E` and write
$\lambda$ for `Hitchin.Dilation.ofGm E.baseAction`. Using good characteristic
and preservation of the simple roots, the proof applies
`ToralTwistLinearizationStatement.hasWeightedLinearization` to obtain
weighted coordinates for $\lambda$. Each principal degree $j$ contributes
a locally free module $F_j$ of constant rank and positive weight $j+1$
(`kostantWeight`, cf. Ngô §1.2, p. 10).

Twisting by a line bundle $D$ gives $\mathfrak c_D$, the value of
`Hitchin.twistedBundle` at $\lambda$ and $D$ (Ngô pp. 56 and 58).
`HasWeightedLinearization.isLinearCoefficientFamily` uses the tensor
formula `Hitchin.weightedTwist` to identify its points over each test
scheme with tuples of sections of the pullbacks of
\[
  F_j\otimes D^{\otimes(j+1)}.
\]
The finite family of modules and the weights are fixed before $D$ varies.
This gives `IsLinearCoefficientFamily` without choosing a common finite
étale splitting cover or a square root of $D$.

## Restriction and flatness

The proof applies `Hitchin.linearJetInterpolation` and
`Hitchin.linearFlatJetEvaluation` to this same family. For given bounds
$r,L$, the degree thresholds are uniform over the algebraically closed
extension field, at most $r$ discs with distinct centres, the common length
$N\le L$ and the chosen trivializations. The first theorem realizes every
tuple of coefficients by a section. The second gives flat evaluation from
the base change of any representing scheme to the affine space of tuples,
with the prescribed `jetTuple` formula on all field-valued points over the
extension field. The common length suffices for the interpolation with
lengths $N_i\le L$ on p. 103, since one can extend the prescribed tuples
to length $L$ by zeros and then truncate.

The registered source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
