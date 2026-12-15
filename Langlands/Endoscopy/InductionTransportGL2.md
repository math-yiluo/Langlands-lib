# Weyl transport between the two Borels of GL₂

Work in `Langlands.Endoscopy.InductionTransport.GL2`. Let $F$ be a finite
extension of $\mathbf Q_p$ with topological data `T`. Take the upper Borel $B$
and the matrix
$$
w=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
`blocks` has two singleton blocks, so `BlockShape.singletons_mem_parabolic_iff`
identifies its parabolic with $B$. The parabolic of `oppositePair F` is
$wBw^{-1}$. Conjugation reverses both matrix indices by
`GeneralLinear.weylLong_conjugate_entry`, so this is the lower Borel $B^-$.

## Normalized sections

Let $\sigma$ be any complex representation of the singleton-block Levi on $V$.
Inflate it to $B$ by the diagonal projection. On $B^-$ the conjugate Levi
projection reads the diagonal in reverse order. For diagonal entries $(a,d)$,
the two covariance factors on $V$ are therefore
$$
 \left(\frac{|a|_F}{|d|_F}\right)^{1/2}\sigma(a,d)
 \quad\text{and}\quad
 \left(\frac{|d|_F}{|a|_F}\right)^{1/2}\sigma(d,a),
$$
respectively. Here $|\cdot|_F$ is the normalized absolute value. The scalar
factors `upperHalf T` and `lowerHalf T` use the block determinant formula
(`leviModulus_singletonLevi`) and its conjugate, with open kernels. In
`weylChange T σ`, `conjugateParabolicHalfModulus_parabolicEquiv` matches these
characters across $b\mapsto wbw^{-1}$, and `leviProjection_parabolicEquiv`
matches the inducing actions. The value map is the identity on $V$.

For $R(x)f(g)=f(gx)$ the two resulting equivalences have different target actions.

| Lean term | Value at $g$ | Action of $x$ on target |
| --- | --- | --- |
| `weylPullback T σ` | $Df(g)=f(w^{-1}gw)$ | $R(wxw^{-1})$ |
| `weylLeft T σ` | $Lf(g)=f(w^{-1}g)$ | $R(x)$ |

Thus $D=L R(w)$. Only $D$ enters `weylWhittaker T σ ψ`.

## Whittaker character

For a continuous nontrivial unitary additive character $\psi$ of $F$, the
upper character `standardCharacter ψ 1` sends $1+xE_{12}$ to $\psi(x)$.
Conjugation by $w$ carries this element to $1+xE_{21}$. `lowerCharacter`
composes the upper character with the inverse subgroup equivalence.
`lowerCharacter_apply` evaluates it at the lower entry (index `(1,0)` in Lean)
by reducing the one-term sum and reversing indices. Both entries of the
antidiagonal of $w$ equal $+1$, so the lower character has the same sign.
The equivalence of spaces of equivariant functionals sends
$\ell$ to $\ell\circ D^{-1}$. It makes no assertion about their dimension
or a distinguished integral.

## Example over the 3-adic numbers

Take the trivial Levi representation on $\mathbf C$ and a character trivial on
$\mathbf Z_3$ with $\psi(1/3)\ne 1$. The following terms specialize all three
maps without supplying any character-matching hypotheses.

```lean
import Langlands.Endoscopy.InductionTransportGL2
import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof

open Langlands Endoscopy.InductionTransport GL2 HarmonicAnalysis
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev K := PadicField.rational 3
private abbrev t : K.TopologicalData := PadicField.rationalTopologicalData 3
private abbrev σ := Representation.trivial ℂ (blocks.Levi K.Carrier) ℂ
private def ψ : letI := t.topology
    UnitaryAdditiveCharacter K.Carrier := (exists_padic_unitaryAdditiveCharacter 3).choose
#check weylPullback t σ
#check weylLeft t σ
#check weylWhittaker t σ ψ
```

## Origin

This example specializes the normalized covariance and Whittaker datum of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, `agikms-2410-13504-v3`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.2–1.4, pp. 16–18. The comparison of left translation and conjugation
comes from §1.8, p. 27 and §2.1, especially the proof of Lemma 2.1.5,
pp. 36–37. Here the automorphism is ordinary inner conjugation by $w$.
