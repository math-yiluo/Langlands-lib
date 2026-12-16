# Cameral covers and marked parameters

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.5, pp. 60–61, defines the cameral curve and the open $A^♥$. The
open $A_∞$ occurs in §4.10, p. 71, and the scheme of pointed parameters in
§5.3.1, pp. 93–94. The source is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The family and its regular locus

Let $X$ and $S$ be schemes over $B$. For a map $π:T\to C$ over $X$ and
$a:S\times_B X\to C$ over $X$, `cameralCover X π a` is the projection from
$T\times_C(S\times_B X)$ to $S\times_B X$. Finiteness and flatness each
pass from $π$ to this projection by base change. In the Hitchin setting take
the twisted map $\mathfrak t_D\to\mathfrak c_D$ and its regular semisimple
open `rs` in the target. For the universal curve use `a := evaluation X e`,
where `e` represents the base of sections on $S=A$.

`regularOpen X rs a` is the inverse image of `rs`. For smooth $X/B$ its
image under projection to $S$ is open by smooth base change and openness of
smooth morphisms. This image is `genericallyRegular X rs a`. It selects
fibres meeting the regular open, which on irreducible fibres means the open
is dense. `family_isPullback` cancels the cartesian square defining the
family from the square defining the changed family. Thus the image formula
for a cartesian square of schemes gives `genericallyRegular_pullback` for
every change of parameter scheme.

## Pointed parameters

A map $x:S\to X$ over $B$ gives a section `mark X x` of the projection.
`regularAt X rs a x` is the open where the marked value belongs to `rs`.
The section itself witnesses membership in `genericallyRegular` there.
`pointedBase X rs a π x` is the pullback of the cameral cover along this
section restricted to `regularAt`. Pasting the two pullback squares shows
that it equivalently parametrizes lifts of the marked value to $T$.
For a fixed geometric mark use the parameter scheme extended to its field
of definition and the constant map at the mark.

These constructions accept the toral map and open as inputs. Identifying
the open with the étale locus and obtaining the Weyl torsor there require
properties of the toral map. Neither property follows from the pullback
construction alone.
