# Compact realization for stable auxiliary orbital values

Arthur, *A stable trace formula III*, p. 8 and §3, uses the character
on the full inverse image of the prescribed centre. The compact variant
in the argument around (3.9) motivates working with compact support
modulo this whole group. The result here is a realization lemma about
regular orbital integrals. It assumes a compact auxiliary interpolant on a
section and proves the existence of a compact interpolant modulo the full
centre on the entire indicated regular set.

Fix `C : FullCentre Y`, projected and full heights
related by `HeightComparison`, and assume `C.CompactFibres D`, compactness of
each fibre of the full height homomorphism on `C.lifts`. The zero fibre
is also compact as a subset of the subgroup by `compact_zero`. The
character on `C.lifts` is locally constant. The regular points under
consideration form a translation-invariant set $J$. The function $E$ on
regular points satisfies $E(zp)=\zeta(z)^{-1} E(p)$ for $p\in J$.
`RegularData` records both requirements. All assertions are for the given
auxiliary system, in characteristic zero for the stable translation formula.

`average_on_section` starts with an auxiliary test representing $E$ on
$J$ at heights in $T$. The distinct character-normalized translates by
elements with zero projected shift form a finite set by `finite_orbit`.
Each is an auxiliary test with the same regular values there, by the
stable orbital translation identity and the law for $E$. Take their
arithmetic mean in the test space. It retains the values and its underlying
function is fixed by all these twists by `centralTwist.average_fixed`.

`compactOrbital` is the linear image of the compact tests modulo `C.lifts`
under the orbital map at the projected heights. It lies in the image of
the full almost compact space. In `realize_compact`, take a representative
of the given compact auxiliary class and apply the averaging lemma. Its
support is compact modulo the kernel by `kernel_support`, hence compact
modulo `C.lifts`. The assumed `HeightSection` allows
`centralCompact_extension` to extend this uniformly smooth test from $T$.
`eval_on_section` checks orbital agreement by identifying the relevant
slice with a clopen cut of the averaged test. Finally translate each point
of $J$ to the section. The inverse character factors on the two sides
cancel by `equivariant` and the given law, proving agreement on $J$.
