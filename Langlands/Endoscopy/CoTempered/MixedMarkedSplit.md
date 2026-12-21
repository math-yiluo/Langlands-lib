# The split comparison of the two marked classes at the same type

`MixedMarkedSplitStatement` gives, when the GL pair has the same type as the original group, the data with which the proof of Lemma 7.6.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), §7.6, pp. 132–137, compares the pairings of the smaller parameter $\psi'$ with those of its dual $\widehat\psi'$. These are the fields `Y`, `diag`, `T`, `s`, `norm`, `paired`, `move` and `inverse` of `MixedMarked.Data`, with `norm` at the universe `max u ul`. The file states the result and does not prove it.

## The comparison in the source

In case (c) of Lemma 7.2.3 the smaller parameter is $\psi' = \psi_{\mathrm{GL}}\oplus\psi_0'\oplus{}^c\psi_{\mathrm{GL}}^\vee$, and $\psi_0'$ is the dual of $\widehat\psi_0' = \phi_{\sigma_0'}\oplus\rho_1\boxtimes S_{2x}\boxtimes S_2$. In the proof of Lemma 7.6.2 the source notes that $\widehat\psi'$ satisfies the assumption of Corollary 4.5.3 and applies that corollary with
$$\widehat\psi'_+ = \phi_{\mathrm{GL}}\oplus\phi_{\sigma_0'}\oplus\rho_1\boxtimes S_{2x}\boxtimes S_2,\qquad \widehat\psi'_- = \phi_{\mathrm{GL}}.$$
Corollary 4.5.3 combines Lemma 4.4.4 (2), which writes the quotient of the two pairings as $\beta(\widehat\psi')/(\beta(\widehat\psi'_+)\beta(\widehat\psi'_-))$, with Proposition 4.5.2, which computes each $\beta$ from twisted GL Aubert duals.

In the Library the blocks of $\widehat\psi'$ form a `MixedSplit.Family` whose mixed block is the block $\rho_1\boxtimes S_{2x}\boxtimes S_2$ and whose last block is the GL block $\phi_{\mathrm{GL}}$, here `swapRep c.X.D.factors.gl`. The comparison of pairings is a `MixedPairing.Comparison` `T` from the key `y` of $\widehat\psi'$ to the key `x`. The mixed split takes as input the normalized operators `MixedSplit.Normalizations` of `Y`, `T` and an element `s` of the component group of `y`. The theorem `MixedSplitInput.normalizations` produces them from GL inputs for the two positive factors `T.pos 0` and `T.pos s` and from the scalars of the two negative factors `T.neg 0` and `T.neg s`.

## Declarations

Both declarations are in the namespace `Langlands.Endoscopy.CoTempered`.

- `MixedMarkedSplit.Hatted X C R dual hρ hg Y` collects the properties of a hatted family `Y` that `MixedHattedStatement` establishes:
  - a diagonal decomposition `MixedRank.Diagonal` of `Y.X` for the blocks of the replacement `MixedShift.replacement X C dual hρ hg`;
  - every block dimension `Y.d j` is positive;
  - labels `z : Fin (Y.m + 1) → W × ℕ+ × ℕ+` that list the ambient blocks of the replacement, such that each block `Y.X j` is simultaneously conjugate to `arthurBlock τ (z j).2.1 (z j).2.2` for an L-representation `τ` that is trivial on the Deligne `SL₂` and whose Weil representation has the single constituent `R.basis (z j).1`.
- `MixedMarkedSplitStatement` is stated below.

## Premises

The statement is an implication from three statements of the Library:

- `MixedHattedStatement`, which builds the hatted family;
- `MixedBlockShapeStatement`, the shape $\phi_0\boxtimes S_2$ of the mixed block;
- `MixedOperatorsGLStatement`, the GL operators of Proposition 4.5.2.

## Hypotheses

The binders `c`, `C`, `D'`, `E`, `x y z`, `p`, `N`, `j`, `q`, `H`, `h`, `L`, `dual`, `hg`, `hρ` and `A` are those of `MixedMarkedStatement`. The hypotheses are:

- `C.CaseC`: the chain is in case (c) of Lemma 7.2.3.
- Same type. For one sign `ε`, every block `(c.blocks.block i).A` and the GL block `c.X.D.factors.gl` have parity `ε` for the action `c.X.D.factors.action`.
- Weil classes. A family `ρ` of L-representations, trivial on the Deligne `SL₂`, with `ρ C.ρ` having the single Weil constituent `c.blocks.basis C.ρ`, and `E.A` simultaneously conjugate to $\rho_1\boxtimes S_{d-1}\boxtimes S_2$, that is to `arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2`. These are the hypotheses of `MixedHattedStatement`.
- `StarMixedFacts R x` and `y.G = x.G`: the character facts hold for every key of degree at most that of `x`, and `y` has the group of `x`.
- The inputs of `MixedOperatorsGLStatement`: a continuous involution `σ` of `E` over `F` with `σ = 1` exactly when `c.X.D.factors.lift = none`, a `σ`-invariant additive character `ψW`, and a full correspondence `cor` for `E`.
- The comparison. A `MixedPairing.Comparison J y x` `T` such that `T.dual (A.J.ambient v) = v` for every `v`.
- The negative factors. Write `s₀ = T.move.symm (p.component p.flipAll)`, the element of the component group of `y` that `T.move` sends to the component of the word flipping every block of `p`. Then `(T.neg 0).beta = 1`, and `(T.neg s₀).beta` is the cross sign `MixedCross.sign c.X.D.factors.lift (fun _ : Fin 1 => swapRep c.X.D.factors.gl)` of the GL block.
- The positive factors. For every `Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)` with `MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y`, a `MixedSplitInput.FactorInput` for the whole family `Y.X` and `T.pos 0`, and one for the family without its last block, `fun i : Fin Y.m => Y.X i.castSucc`, and `T.pos s₀`. The family `Y` is built in the proof from `MixedHattedStatement`, so these inputs are assumed for every family with the properties that statement gives.

## Conclusion

There is a family `Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)` with a diagonal decomposition `MixedRank.Diagonal c.X.D.factors.lift Y.X (MixedShift.replacement c.X C dual hρ hg).blocks`, and there is `s : Packet.A (B.P y).I` such that:

- `MixedSplit.Normalizations c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl) c.X.D.factors.ψE c.X.D.factors.μ Y T s` is nonempty, at the universe `max u ul`;
- `B.Paired y`;
- `T.move s = p.component p.flipAll`;
- `T.dual (A.J.ambient ((B.packet x).label (N.matchOcc j))) = (B.packet x).label (N.matchOcc j)`.

## Proof outline

The following argument shows that the statement holds.

- Apply `MixedHattedStatement` to `c.X`, `C`, the realization `c.blocks`, `ε`, `ρ` and `E.A`. Its last conjunct, at `dual`, `hρ` and `hg`, gives `Y` and the data of `MixedMarkedSplit.Hatted … Y`, in particular the diagonal decomposition.
- Shape. `MixedBlockShapeStatement` with `τ = ρ C.ρ` and `b = c.blocks.basis C.ρ` gives `MixedOperators.Shape E.A`. Transport it along `Y.mixedDim` and `Y.mixed` to the block `Y.X Y.k.castSucc`.
- Take `s = s₀`. Apply `MixedSplitInput.normalizations` with `hsd = c.X.D.factors.selfDual`, the shape, the positive dimensions from `Hatted`, the two factor inputs at `Y`, and the two signs. The sign `minus` is transported along `Y.glDim` and `Y.gl` from `swapRep c.X.D.factors.gl` to the last block `Y.X (Fin.last Y.m)`.
- `B.Paired y` is the first component of `StarMixedFacts R x` at `y`, since `y.G = x.G`.
- `T.move s₀ = p.component p.flipAll` is `AddEquiv.apply_symm_apply`, and the last equation is the hypothesis on `T` at the marked label.
