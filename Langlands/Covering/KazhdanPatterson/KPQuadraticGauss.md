# Gaussian weights for a quadratic cover

`Quadratic.exists_gauss` supplies the coefficients for a square-class decomposition of the simple intertwiner. Let $F$ be a characteristic-zero nonarchimedean local field, $\psi$ a nontrivial unitary additive character and $dx$ additive Haar measure. For either quadratic Hilbert pairing $H$ and a faithful coefficient character $\varepsilon$, there are a scalar $d$ and a function $G$ on $F^\times$ satisfying
\[
 G(1)=1,\qquad G(ab)=G(a)G(b)\varepsilon(H(a,b)),\qquad G(ay^2)=G(a)/|y|.
\]
For every $a$ there is a compact set $K_a$ such that
\[
 \int_L \psi(ax^2)\,dx=dG(a)
\]
for every compact open additive subgroup $L$ containing $K_a$.

## Derivation from the Weil index

On a field in universe zero, write $C_a$ for the Fourier inversion constant of the bicharacter $\psi(2axy)$ relative to $dx$. Polarization identifies this bicharacter with that of $x\mapsto\psi(ax^2)$. The annihilator of a fixed compact open additive subgroup is the inverse image under multiplication by $a$ of its annihilator for $a=1$. The product formula for $C_a$ in `Theta.WeilIndex.Defs` and `map_mul_left_addHaar` therefore give $C_a=C_1/|a|$.

`Theta.setIntegral_eq_weilIndex` applies once $L$ contains the annihilator of a compact open subgroup on which the quadratic character is trivial. Its formula yields
\[
 d=\sqrt{C_1}\,\mathrm{weilIndexOne}(\psi),\qquad
 G(a)=\mathrm{normalizedWeilIndex}(a,\psi)/\sqrt{|a|}.
\]
The normalized Weil index identities in `Theta.WeilIndex.OneDimensional` give both laws. `KTheory.hilbertNormResidue_quadratic` identifies the sign with the order-two norm-residue symbol. A faithful complex character preserves that sign, and inversion does not change it.

For general field universes, `small_model` uses the finite extension of the $p$-adics associated to $F$ and its universe-zero model. Transport along the resulting bicontinuous field isomorphism preserves the Hilbert pairing and the residue-normalized absolute value. Push forward $dx$, pull back $\psi$ by the inverse, and apply the change of variables for a measurable embedding. Compact sets and compact open additive subgroups correspond under the isomorphism, which transports the same stabilization property back to $F$.
