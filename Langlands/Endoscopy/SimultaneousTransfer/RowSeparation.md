# Separating classes by changes of the pairing

In the setting of [RowVariation](RowVariation.md), write $Z$ for the
full centralizer of the strongly regular point $p$ and $H=H^1(F,Z)$.
The following finite duality argument gives a criterion for the character
rows of the inversion problem in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92. It applies also
when $Z$ is disconnected.

## Available characters

A `RowSet` is a nonempty set $U$ of rows through $p$. It `Allows` a
character $\psi$ of $H$ if for each $b\in U$ some $r\in U$ realizes the
shift by $\psi$ from $b$. In particular these rows have equal relative
root terms. At a point in the rational class indexed by $a$, the inverse
pairing for $r$ is $\psi(a)$ times the one for $b$.

`shifts` is the subgroup of available characters. The identity is available,
shifts compose, and inverse characters are nonnegative powers because the
dual of $H$ is finite. `Separates` means that for every $a\ne 1$ there is
an available $\psi$ with $\psi(a)\ne 1$. Finite abelian duality then
identifies the subgroup with the full dual, since its annihilator is
trivial. Choosing any initial row gives `FullVariation`. Conversely, given
`FullVariation`, take all rows obtained from its initial row by a character
shift. Given one such row for $\chi$, a row for $\psi\chi$ realizes the
shift by $\psi$ from it, by reversing the first comparison. Thus this set
allows every character, proving `fullVariation_iff`.

## Enclosing torus

Let $j:Z\to T$ come from an [enclosing torus](CentralizerTorus.md).
`TorusShifts` asks for shifts inside $U$ from every starting row by each
fixed dual point of $T$, evaluated by the normalized local Tate cup on
$j_*a$. By local torus duality these include pullbacks of all characters of
$H^1(F,T)$. Such characters detect every $a$ with $j_*a\ne 1$. Consequently
`TorusShifts.separates_iff` reduces `Separates` to `KernelSeparation`, which
only tests $a\ne 1$ with $j_*a=1$. `TorusShifts.characters` obtains the
character table on rational classes from these two hypotheses. The
criterion leaves existence of the specified changes of endoscopic data
open.
