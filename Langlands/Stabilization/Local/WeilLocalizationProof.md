# Proof of localization for two-term Weil classes

`WeilLocalization.localization` proves `WeilLocalization.Statement`, the
cohomological step of Mœglin–Waldspurger X.7.5 (1), vol. 2,
pp. 1234–1235. Its two parts are the surjectivity `projection_onto` and,
for every two-term complex `D`, the injectivity `localization_injective`
together with the finiteness criterion `finite_iff_images`.

## The Galois image

`projection_onto` uses `WeilMapSystem.IsLocalWeilMap.exists_level` at
$E$. Up to conjugation, this gives a local-to-relative Weil map for a
place of $E$ above $p$. By `RelativeWeilGroup.range_projection_comp_eq`
its projection to $\operatorname{Gal}(E/F)$ has image the decomposition
group. Every Galois automorphism preserves that place since it is the only
one above $p$. The decomposition group is therefore the whole group.
Conjugating the requested element before lifting it gives surjectivity
for the original map. This is the surjective half of the bijectivity of
the localization $\operatorname{Gal}(E/F)\to\operatorname{Gal}(E_p/F_p)$,
which X.7.5 asserts on p. 1234 when $E\otimes_F F_p$ is a field.

## Equivalence of the global pairs

`equivalent_of_local` works with any homomorphism $q:W\to\Gamma$ and
local map $j:L\to W$ with $q\circ j$ surjective. Suppose two cocycle
pairs agree on the kernel in their first component and are equivalent
after pullback to $L$. Fix the element $a$ witnessing this local
equivalence in the right-action convention of I.1.12, vol. 1, pp. 17–18.
The equality for the second component already holds globally. For any
$g\in W$ choose $l$ with $q(j(l))=q(g)$ and write $g=k j(l)$ with
$k\in\ker q$. Since $k$ acts trivially, the cocycle law gives

$$
 f'(g)=f'(k) f'(j(l))=f(k) a^{-1} f(j(l))g(a)=a^{-1} f(g)g(a).
$$

Thus the same $a$ witnesses global equivalence. `localization_injective`
applies this argument to quotient representatives. `finite_iff_images`
uses injectivity and the containment of the joint image in the product
of the two images. The converse follows by taking images of a finite set.
