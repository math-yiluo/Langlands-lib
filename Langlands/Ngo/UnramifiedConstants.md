# Constants over the algebraic unramified integers

`Langlands.Ngo.UnramifiedConstantsStatement` starts with a nonarchimedean
local field $F$ and a finite field $k$ acting on its integers. Let $R$
be the integers of the inertia fixed field inside a separable closure.
Give its residue field $L$ the action of $k$ obtained by reduction.
Then $L$ is an algebraic closure of $k$, every unit of $L$ has finite
order and the residue map has a ring section respecting $k$.

This is an internal step for the centre calculation in Ngô §3.9.
The section gives a retraction of the closed point over $k$ for use in
`TwistedArcCentreStatement`. Finite order of the values of characters
on that point allows the lifted values to enter `CentralTorsionStatement`.
The section is over the algebraic unramified integers, before completion.
