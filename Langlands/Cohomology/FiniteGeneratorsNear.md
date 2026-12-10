# Finite generation on neighborhoods

`HasFiniteGeneratorsNear` asks for a finite row of sections on an open
neighborhood of a set, with the epimorphism from the free sheaf that
expresses local generation. A sheaf of finite type admits such a row near
each point by evaluating the generating sections of one member of its
local generators cover.

`epi_freeToOver_of_section_combinations` shows that generation passes
to a row expressing the restrictions of the original generators.
This follows by substituting the expressions into the local combinations
for an arbitrary section. Restricting the generating row is a special case.

`exists_generating_row_sup` glues any two compatible rows of sections by
the sheaf pullback condition for a binary open cover. The resulting row
generates near each point because its restriction to an open containing
that point already generates there. This is the sheaf gluing step after
the analytic change of generators in Cartan's box argument.
[Cartan, exposé 19, §§2–3](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
