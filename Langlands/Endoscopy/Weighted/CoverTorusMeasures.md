# Choosing the covering stabilizer measure

`RationalLie.CoverTorusMeasuresStatement` formalizes the local measure
choice of Waldspurger, *À propos du lemme fondamental pondéré tordu*
(2009), §4.4, p. 144, after (1). The Lie measure on the original
stabilizer, transported by conjugation, is the product of the one
obtained from the unramified centre and the one used to normalize the
stabilizer in the derived cover. The chart formulation below makes the
local volume comparison explicit. The statement is given here without
its existence proof.

Let $i:H\to G$ be a morphism of connected reductive groups over a
nonarchimedean local field of characteristic zero. Assume the central
product reduction `CoverReduction` for integral models of these groups
and the bound `WaldspurgerGroupBound F G`. Take Lie elements $Y$ of
$G$ and $X$ of $H$ with nonvanishing Lie discriminant and full
centralizers represented by maximal tori. Write $T=G(F)_Y$ and
$S=H(F)_X$. The only matching condition on these stabilizers is

$$ h\in S\quad\Longleftrightarrow\quad a\,i(h)\,a^{-1}\in T $$

for the chosen $a\in G(F)$. For every Haar measure on $T$, the
conclusion asks for a right invariant Haar measure on $S$ and the
measured exponential charts of `CoverTorusMeasures`. These charts
compare neighbourhoods of zero in the Lie centre and the kernel of
$\operatorname{ad} X$ with neighbourhoods of one in the centre, $S$
and $T$. The chart into $T$ uses the product followed by conjugation
by $a$. The centre uses the measure of mass one on the integral model.

`CoverReduction.exists_orbit` proves that this local choice suffices
for the quotient measure on the cover. It applies `quotient_exists`
with the hyperspecial Haar measure on $H(F)$ and the selected
stabilizer Haar measure. Closedness follows from `stabilizerStatement`.
The resulting `OrbitMeasure` retains the chosen subgroup measure, so
all three charts remain valid.
