# Induction of local constants in arbitrary virtual degree

`Langlands.LocalFactor.Inductive.systemInductionCorrection` proves
`SystemInductionCorrectionStatement` for every p-adic field `F`, with both
universe parameters `uF` and `uV` arbitrary. Fix a system `ε` over the common
algebraic closure of `F`, finite intermediate fields $E\subseteq L$, an
additive character $\psi$ of $E$ and arbitrary additive Haar measures
$\mu_E,\mu_L$. Write $\psi_L=\psi\circ\operatorname{Tr}_{L/E}$ and let
$u=[1_L]$ be the class of the trivial Weil character line over $L$.

## Proof

For a virtual representation $y$ of $W_L$, put
\[
 R(y)=\varepsilon_E(\operatorname{Ind}_{L/E}y,\psi,\mu_E)\,
      \varepsilon_L(y,\psi_L,\mu_L)^{-1}.
\]
The proof writes the group of complex units additively as `Additive ℂˣ`.
In this notation `ratio` is the difference of two additive homomorphisms
from `NonabelianSystem.valueAddHom`. The first is composed with
`CommonClosure.induce` and the second uses `CommonClosure.traceCharacter`.
Both use the additivity clause of `IsSystem`.

Let $n=\deg(x)\in\mathbb Z$. By
`ExactGrothendieckGroup.degree_characterClass`, $\deg(u)=1$, so
$x-nu$ lies in `CommonClosure.DegreeZero`. The `InductionRelation` clause
of the same system gives $R(x-nu)=1$ for the two measures already fixed.
Applying `map_sub` and `map_zsmul` gives $R(x)=R(u)^n$. Moving the second
term of the difference to the right and applying `Additive.toMul` yields
\[
 \varepsilon_E(\operatorname{Ind}_{L/E}x,\psi,\mu_E)
   = R(u)^n\,\varepsilon_L(x,\psi_L,\mu_L).
\]
Thus the correction is the ratio on the trivial line, with an integer
power even when the virtual degree is negative.

## Source and scope

John Tate, *Number theoretic background*, Corvallis Part II (1979),
(3.4.1)–(3.4.3) and (3.4.8), printed pp. 14–15 (PDF pp. 23–24),
`tate-1979-number-theoretic-background`, SHA-256
`c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`.
Tate gives additivity, measure independence in degree zero and induction
with the trace character in degree zero. The formula above is a consequence
for a supplied common-closure system. The proof needs no normalization of
either Haar measure and makes no choice of a system.
