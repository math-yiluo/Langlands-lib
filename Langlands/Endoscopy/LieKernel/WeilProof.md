# Weil constants for the invariant pairing (proof)

The module `Langlands.Endoscopy.LieKernel.WeilProof` proves
`Langlands.Endoscopy.LieKernel.WeilStatement` (module `Langlands.Endoscopy.LieKernel.Weil`,
[statement page](Weil.md)) as the theorem `Langlands.Endoscopy.LieKernel.weil`, in the
statement's universe `u` of the field and the Lie algebra. The auxiliary lemmas are in the
namespace `Langlands.Endoscopy.LieKernel.WeilProof`.

## Statement

Let $F$ be a nonarchimedean local field of characteristic zero, $\psi$ a unitary
nontrivial continuous additive character of $F$, and $B$ the symmetric nondegenerate
invariant form `P.pairing.form` on $V = \mathfrak g(F)$ (the type `Space G`). Put
$f(x) = \psi(B(x,x)/2)$ and $\gamma = $ `P.gamma`, the Weil index of $f$. Then:

1. $f$ is a character of second degree, and its bicharacter is $(x,y)\mapsto\psi(B(x,y))$;
2. $|\gamma| = 1$ and $\gamma^8 = 1$;
3. there is a compact open subgroup $M \subseteq V$ such that for every compact open
   subgroup $L \supseteq M$, $\int_L f\,dX = \gamma$ for the self-dual measure `P.dx`, and
   for every additive Haar measure $dV$ the integral $I = \int_L f\,dV$ is nonzero with
   $\gamma = I/|I|$;
4. for an orthogonal basis $(v_i)_{i \in \mathrm{Fin}(n)}$ of $V$,
   $\gamma = \prod_i \gamma\big(t \mapsto \psi(B(v_i,v_i)\,t^2/2)\big)$;
5. if a linear equivalence $e : V \to W$ onto the Lie algebra $W$ of a second group, with
   pairing $Q$ and character $\psi'$, satisfies $\psi'(Q(ex, ex)/2) = \psi(B(x,x)/2)$ for all
   $x$, then the two Weil indices agree.

## Proof

The topological instances of `Space G` that the Weil index needs (topological additive
group, local compactness, second countability, an exhaustion by compact open subgroups,
Hausdorff) come from the finite dimensionality of $V$ over $F$ and its module topology:
`IsModuleTopology.isTopologicalAddGroup`, `locallyCompactSpace_of_finiteDimensional`,
`secondCountableTopology_of_finiteDimensional`, `compactOpenExhaustion_of_finiteDimensional`
and `t2Space_of_finiteDimensional`. The same lemmas supply them for $F$, for $F^n$ and for
the second Lie algebra $W$.

### Clause 1: second degree and polarization

- `WeilProof.halfPhase_add`. For a symmetric form $B$ with $2 \ne 0$ in $F$,
  $B(x+y,x+y)/2 = B(x,x)/2 + B(y,y)/2 + B(x,y)$, so
  $f(x+y) = f(x)\,f(y)\,\psi(B(x,y))$, where $\psi(B(x,y))$ is
  `UnitConjugation.pairingCharacter ψ B x y`.
- `WeilProof.isCharacterOfSecondDegree_halfPhase`. This is
  `IsCharacterOfSecondDegree.of_bicharacter` applied to four facts: the bicharacter
  $\psi\circ B$ is self-dual for symmetric nondegenerate $B$
  (`UnitConjugation.isSelfDualBicharacter_pairingCharacter`); $|f| = 1$
  (`UnitaryAdditiveCharacter.norm_complex`); $f$ is locally constant, because $\psi$ is
  locally constant (`isLocallyConstant_of_continuous_addChar`) and $x \mapsto B(x,x)/2$ is
  continuous (`IsModuleTopology.continuous_bilinear_of_finite_left`); and the
  identity of `halfPhase_add`.
- `WeilProof.secondDegreeBicharacter_halfPhase`. The bicharacter of a nonvanishing function
  satisfying `halfPhase_add` is $\psi\circ B$ (`secondDegreeBicharacter_eq`; $f$ does not
  vanish by `WeilProof.halfPhase_ne_zero`, since $|f(x)| = 1$).

### Clause 3: a uniform threshold

`WeilProof.exists_threshold`, for any character of second degree $f$ on a locally compact
second-countable group with an exhaustion by compact open subgroups. The lemma
`IsCharacterOfSecondDegree.exists_addSubgroup_eq_one` gives a compact open subgroup $M_0$ on
which $f = 1$. Take $M$ to be the annihilator of $M_0$ for the self-dual bicharacter; it is
compact (`IsCharacterOfSecondDegree.isCompact_annihilator`) and open
(`IsSelfDualBicharacter.isOpen_annihilator`). For a compact open $L \supseteq M$ and any Haar
measure $dV$, `setIntegral_eq_weilIndex` gives
$\int_L f\,dV = \sqrt{C(dV)}\,\gamma(f)$, where $C(dV) > 0$ is the Fourier constant of $dV$
for the bicharacter (`bicharacterFourierConstant_pos`). For the self-dual measure,
$C = 1$ (`bicharacterFourierConstant_selfDualMeasure`), which gives $\int_L f\,dX = \gamma(f)$.
For general $dV$, $\gamma(f) \ne 0$ (`weilIndex_ne_zero`) and $|\gamma(f)| = 1$
(`norm_weilIndex`) give $I \ne 0$ and $|I| = \sqrt{C(dV)}$, hence $I/|I| = \gamma(f)$. In the
main theorem the bicharacter is rewritten to $\psi \circ B$ by clause 1, so that the
self-dual measure is `P.dx`.

### Clauses 4 and 5: orthogonal bases and isometries

- `WeilProof.form_equivFun_symm`. In the coordinates $t$ of a basis with
  $B(v_i, v_j) = 0$ for $i \ne j$, $B(x,x) = \sum_i B(v_i,v_i)\,t_i^2$.
- `WeilProof.isCharacterOfSecondDegree_mul_sq_half`. For $a \ne 0$, the phase
  $t \mapsto \psi(a t^2/2)$ on $F$ is the half phase of the symmetric nondegenerate form
  $(s,t) \mapsto a s t$, hence a character of second degree by clause 1.
- `WeilProof.weilIndex_halfPhase_basis`. The coordinate map $F^n \to V$ of the basis is a
  linear equivalence, hence a topological additive isomorphism
  (`HarmonicAnalysis.linearEquivToContinuousAddEquiv`). The Weil index is invariant under
  such isomorphisms (`weilIndex_comp_addEquiv`). Pulled back to $F^n$, the phase is
  $t \mapsto \prod_i \psi(B(v_i,v_i)\,t_i^2/2)$ by `form_equivFun_symm`, and the index of a
  product phase on $F^n$ is the product of the indices (`weilIndex_pi`). Each factor is a
  character of second degree by the previous lemma, since $B(v_i,v_i) \ne 0$ for an
  orthogonal basis of a nondegenerate form
  (`LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft`).
- `WeilProof.weilIndex_halfPhase_linearEquiv`. The equivalence $e$ is again a topological
  additive isomorphism, the composed phase is $f$ by hypothesis, and
  `weilIndex_comp_addEquiv` applies.

### Clause 2: norm and eighth power

$|\gamma| = 1$ is `norm_weilIndex`. For the eighth power:

- `WeilProof.weilIndex_mul_sq_half_pow_eight_of_ringEquiv`. Let $S$ be a nonarchimedean local
  field in universe zero and $e : S \to F$ a ring isomorphism that is a homeomorphism. Put
  $\psi' = \psi \circ e$ (`UnitaryAdditiveCharacter.comapSurjective`) and
  $c = e^{-1}(a/2) \ne 0$. Then $\psi(a t^2/2) = \psi'(c\,s^2)$ for $s = e^{-1}(t)$. By
  invariance under the topological additive isomorphism $e^{-1}$
  (`weilIndex_comp_addEquiv`), applied to the character of second degree
  $s \mapsto \psi'(c s^2)$ (`isCharacterOfSecondDegree_mul_sq`), the index of
  $t \mapsto \psi(a t^2/2)$ is the index of $s \mapsto \psi'(c s^2)$, which is the
  one-dimensional index `weilIndexOne (ψ'.scale c)` of the scaled character
  (`weilIndexOne_scale`). Its eighth power is one by `weilIndexOne_pow_eight`.
- `WeilProof.weilIndex_halfPhase_pow_eight`. In characteristic zero, $2$ is invertible, so
  the symmetric form $B$ has an orthogonal basis
  (`LinearMap.BilinForm.exists_orthogonal_basis`). By clause 4, $\gamma^8$ is the product of
  the eighth powers of the one-dimensional indices. Each of these is one by the previous
  lemma, applied to $S = $ `Shrink.{0} F` with the ring isomorphism `Shrink.ringEquiv F`
  and the homeomorphism `Shrink.homeomorph F`. The field is small
  (`LocalFieldTheory.smallLocalField`), and `Shrink.{0} F` carries the transported
  valuative relation (`LocalFieldTheory.shrinkLocalFieldValuativeRel`) under which it is a
  nonarchimedean local field (`LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField`).
  The detour through universe zero is needed because the one-dimensional results of
  `Langlands.Theta.WeilIndex.OneDimensional` are stated for fields in `Type`, while the
  statement allows any universe.

The main theorem `weil` assembles the clauses.

## Origin

W. T. Gan, S. S. Kudla, S. Takeda, *The Local Theta Correspondence* (book draft, 2025),
chapter 3: characters of second degree, 3.1.3, p. 71; stabilization of the Gauss integrals,
Proposition 3.10 and Corollary 3.12, pp. 79–80; invariance of the Weil index and its
multiplicativity, Proposition 3.13, p. 81; the reduction to dimension one, p. 82; the eighth
power, Corollaries 3.15 and 3.20, pp. 81 and 85. J.-L. Waldspurger, *Le lemme fondamental
implique le transfert*, §1.1 p. 154 and §3.1 pp. 162–163, normalizes the constant
`Kernel.gamma` that the statement concerns. The Lean proof follows the route above through
the Library's theory of the Weil index (`Langlands.Theta.WeilIndex.Defs`,
`Langlands.Theta.WeilIndex.OneDimensional`).
