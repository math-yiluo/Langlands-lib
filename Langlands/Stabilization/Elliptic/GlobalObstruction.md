# Obstruction and κ-inversion for a regular elliptic class

`GlobalObstructionStatement` is the regular case of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§6.2–6.5 and Theorem 6.6, pp. 381–384, with the character average (9.6.4), p. 395. It uses `GlobalTorusTateNakayamaStatement` as an explicit duality hypothesis. The simply connected Hasse principle relevant to the first class is `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`, proved by `Langlands.GroupScheme.numberFieldHassePrinciple`.

`RegularDatum.HasObstruction` specifies the graph on `AdelicClasses` in the geometric class of $\psi(\gamma_0)$. For **each** representative $\gamma$ it requires a first class $y$ from `HasFirstClass`. The character value at $\kappa\in\mathfrak K(T_0/F)$ must be the Tate–Nakayama value on $y$ at the image of $\kappa$ in the fixed dual of $T_1$. Thus (6.5.1) is implemented by restriction. The pairing is the one in `HasAdelicTorusValue`, including the positive arithmetic fundamental class and the cocharacter evaluation. The cocycle uses the inverse in the right action of §6.2.

The assertion gives finiteness of $\mathfrak K$, existence and uniqueness of the character, and equivalence of its triviality with the existence of a rational section in the adelic conjugacy class. It also gives the equivalent criterion of membership in the image of localization of rational conjugacy classes. `obstruction` selects the unique character given proofs of the statement and its duality input. With $a$ the adelic class and $\chi$ this character, the asserted identity is

$$\frac{1}{|\mathfrak K|}\sum_{\kappa\in\mathfrak K}\chi(\kappa)
=\mathbf 1_{\operatorname{im}(\mathrm{localize})}(a).$$

The sum takes values in $\mathbb C$ via the inclusion of its units. No additional sign or measure factor enters this average.
