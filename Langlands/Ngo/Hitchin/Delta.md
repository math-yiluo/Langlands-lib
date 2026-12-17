# The invariant δ on the generically regular open

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Corollaire 4.9.4 (printed p. 70) and the opening paragraph of §5.6
(printed p. 100); source `ngo-2010-fundamental-lemma-published`. For
\(a\in\mathcal A^\heartsuit(\bar k)\), Ngô's formula (4.9.4) is
\[
\delta_a=\dim H^0\bigl(\bar X,\ \mathfrak t\otimes_{\mathcal O_{\bar X}}
(\pi^\flat_{a*}\mathcal O_{\tilde X^\flat_a}/\pi_{a*}\mathcal O_{\tilde X_a})\bigr)^W ,
\]
where \(\pi_a:\tilde X_a\to\bar X\) is the cameral curve and
\(\xi:\tilde X^\flat_a\to\tilde X_a\) its normalization. This file defines
this function on the geometric points of the generically regular open, using
the fibrewise defect of `Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect`.
The identification of that defect with the displayed expression (pushforward
along the finite map \(\pi_a\), and \(\mathfrak t\) taken out of \(H^0\)) is
explained in `Langlands.AlgebraicGeometry.EquivariantNormalizationDefect`.

## Setting

The data are those of `Langlands.Ngo.Hitchin.CameralNormalization`: a smooth
curve `X : Over B`, a parameter `a : Parameter X C A` with values in
`C : Over X.left`, a finite cover `π : T ⟶ C`, the open `rs` of `C`, a group
scheme `Wₛ` over the curve acting on `T` by `ρ` with `π` invariant (`hπ`). The
generically regular open is `regularBase X rs a` with the restricted parameter
`regularParameter X rs a`, and `cameralAction` is the action of the pulled back
group scheme on the cameral cover.

For a quasi-split form, Ngô trivializes the outer twist on a finite étale
cover. Here this is a cover `P : Over X.left` with deck sections
`F : DeckSections P Wₛ φ` (module `Langlands.Ngo.Hitchin.SplitAction`): an
action of an abstract group \(D\) on \(P\) over the curve and a homomorphism
from an abstract group \(W\) to the sections of \(W_s\) over \(P\), compatible
with the action \(\varphi\) of \(D\) on \(W\). The split cameral curve is
`splitCameralCover X P π c` \(=\tilde X\times_X P\) (module
`Langlands.Ngo.Hitchin.SplitCameral`), on which `DeckSections.action` gives an
action of \(W\rtimes_\varphi D\). In the split case one takes \(P=X\) and \(D\)
trivial.

## Definitions

- `dualLatticeAction_characterAction` (proved, by `rfl`): for a root datum
  `R`, `dualLatticeAction K (Local.characterAction R)` is
  `Local.lieAction K R`, the contragredient action of the Weyl group on the Lie
  algebra `Local.toralLie K` of the split torus (module
  `Langlands.Ngo.Local.CameralArc`).
- `splitCameralFamily X rs a π P`: the split cameral curve over the generically
  regular open \(U\) (with \(c\) the restricted parameter), viewed as an object
  over \(U\) through the projection of the curve family to \(U\).
- `splitCameralFamilyAction X rs a ρ π hπ P F`: the action of
  \(W\rtimes_\varphi D\) on it: `DeckSections.action` for the deck sections
  pulled back to the curve family over \(U\) (`DeckSections.pullback`) and the
  action `cameralAction`, transported to objects over \(U\) by `Over.map`.
- `cameralDelta X rs a ρ π hπ P F κ`, for a lattice \(L\) with an action
  `κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)`: the
  `Langlands.Ngo.GeometricDeltaFunction` on `(regularBase X rs a).left` whose
  value at a geometric point \(b:\operatorname{Spec}K\to U\) is
  `fibrewiseNormalizationDefect` of the split cameral family with this action
  and `κ`, that is
  \[
  \dim_K\bigl(\mathfrak t_K\otimes_K H^0(\tilde Y_b,\
  \xi_*\mathcal O_{\tilde Y^\flat_b}/\mathcal O_{\tilde Y_b})\bigr)^{W\rtimes D},
  \qquad \tilde Y_b=\tilde X_b\times_X P,
  \]
  with \(\mathfrak t_K=\operatorname{Hom}_K(K\otimes_{\mathbb Z}L,K)\).

For Ngô's \(\delta_a\) one takes for \(L\) the character lattice of the torus
and for \(\kappa\) the action in which \(w\in W\) acts by the Weyl action and
\(d\in D\) by the pinned outer action, \(\kappa(w,d)=w\circ\theta(d)\). On the
split cover, invariants under \(W\rtimes D\) are the invariants under \(W\) of
the twisted Lie algebra on \(\tilde X_a\) (Galois descent along the
\(D\)-torsor \(P\)), which is how Ngô reads (4.9.4) for quasi-split groups; this
file states nothing about that comparison and only makes the definitions.
