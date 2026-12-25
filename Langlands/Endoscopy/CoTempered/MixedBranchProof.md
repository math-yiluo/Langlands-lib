# Proof of the marked same-type reduction

The theorem `mixedBranch` proves [`MixedBranchStatement`](MixedBranch.md), the construction of `MixedCase.Same` for the selected inducing occurrence in case (4c) of the reduction of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), §7.6, pp. 132–137, when the extra GL pair contributes a component generator. The proof uses no mathematics beyond the premises of the statement: it identifies the data that the split comparison and the product calculations need, and assembles their conclusions into `MixedMarked.Data`, to which `MixedMarkedStatement` applies.

Below, `sel` is the selected occurrence, `M` the marked member input, `basis : JacquetBasisA c C b` the Weil representatives, `D : MixedBranch.Factors …` the factor inputs and `G : MixedBranch.Table …` the table hypotheses. The marked occurrence is `⟨sel.occ, j⟩`.

## Two identifications of labels and representatives

1. Equal labels give the selected block. Assume `c.mark.ρ = M.b`. The fields `c.mark.ordinary.marked` and `c.blocks.gl` say that the Weil representation `c.mark.ordinary.weil c.mark.ρ` of the marked line has the single constituent `c.blocks.basis c.X.block`. The field `basis.line.source` of `JacquetOrdinary.OnLine`, together with `M.b = b`, says that `c.mark.ordinary.weil M.b` has the single constituent `c.blocks.basis C.ρ`. Equality of the two singletons and injectivity of the embedding `c.blocks.basis` give `c.X.block = C.ρ`. This is the hypothesis of `MixedProductsStatement` that equal labels force the distinguished block to have label `C.ρ`.
2. The Weil class of the representative. By `basis.second` the L-representation `basis.ρ C.ρ` is trivial on the Deligne `SL₂`. The map `wdWeil (artinNorm …)` evaluates it at $(w, a(w))$, where $a(w)$ is the norm-diagonal element of `SL₂`; since $(w,a(w)) = (w,1)\cdot(1,a(w))$, this equals the value at $(w,1)$. Hence `wdWeil (artinNorm …) (basis.ρ C.ρ)` is the restriction `(basis.ρ C.ρ).val.comp (MonoidHom.inl _ SL₂)` to the Weil group, and `basis.line.target` gives that it has the single constituent `c.blocks.basis C.ρ`. This is the Weil-class hypothesis of `MixedMarkedSplitStatement` for the family `basis.ρ`, so the split comparison uses the same representative as the product calculation.

## The split comparison

3. Apply `MixedMarkedSplitStatement`, with its premises `MixedHattedStatement`, `MixedBlockShapeStatement` and `MixedOperatorsGLStatement`, to `c`, `C`, `X`, `E`, the marked occurrence and `A`. Its hypotheses are: `C.CaseC`; the sign `D.parity` with `D.oldParity` and `D.glParity`; the family `basis.ρ` with `basis.second` and step 2; the conjugacy of `E.A` to `arthurBlock (basis.ρ C.ρ) (C.d - 1).toPNat' 2`; `StarMixedFacts R x` and `y.G = x.G`; the twist `D.σ` with `D.hσ`, `D.continuous` and `D.split`; the character `D.ψW` with `D.invariant`; the correspondence `D.cor` with `D.full`; the comparison `T` with `G.inverse`; and the coefficients `D.zero`, `D.singleton`, `D.whole` and `D.plus`. It gives the family `Y` with its diagonal decomposition, an element `s` of the component group of `y` with normalized operators, `B.Paired y`, the equation `T.move s = p.component p.flipAll`, and the inverse equation at the marked label.
4. The erased component. From `T.move s = p.component p.flipAll` one gets `T.move.symm (p.component p.flipAll) = s`, so `G.erase` reads `A.U.erase s = e (h.places (.inr (G.good, false)))`.

## The endpoints of the two products

5. The residual endpoint. By `G.inverse₀` the comparison `I.P.dual` inverts `A.J.residual`, and `sel.label` says that `I.P.dual (I.F.quotient sel.j)` is the label of `sel.occ`. Injectivity of `I.P.dual` gives `A.J.residual ((B.packet p.residual).label sel.occ) = I.F.quotient sel.j`: the residual image of the inducing member is the head (Langlands quotient) of the selected standard module of `I.F`.
6. The ambient endpoint. Let `tgt` be the class of `A.J.ambient` of the marked label in the group of `y`. The field `G.read` and the inverse equation of step 3 give that `I.run.U.symm tgt` is the class of the marked label `(B.packet x).label (N.matchOcc ⟨sel.occ, j⟩)` in the group of `x`.
7. Apply `MixedProductsStatement`, with its premises `MixedStandardStatement` and `MixedInsertionStatement`, to `C.CaseC`, `sel`, `M` and the marked summand `mark`, with the equalities of factors, residual member, line and retained multiset, step 1, the first product model, the ambient data `G.amb`, the class `tgt` with step 6, and the second product model. It gives two `MixedMarked.Embeds` relations: one at the swapped occurrence `I.swap.occ` with endpoint `I.F.quotient sel.j` in the group of `q.residual`, and, when `c.X.block ≠ C.ρ` or `c.X.D.b < C.d`, one at `G.amb.dual c.y.2` with endpoint `tgt`. Their number of steps `steps C` is by definition `(C.t - C.d) / 2`, the number in `MixedMarked.Data`.

## Assembling the marked data

8. `JacquetAmbientStatement` applied to `G.amb` gives its laws. Apply `MixedMarkedStatement` to `C.CaseC`, the hypothesis that `dual` fixes the labels of `c.X.φ₀`, and the following `MixedMarked.Data`:
   - the split data `Y`, its diagonal decomposition, `T`, `s`, the normalized operators, `B.Paired y`, the equation for `T.move s` and the inverse equation from step 3;
   - the table `I.T`, the swap `I.swap`, the ambient data `G.amb` with its laws and `G.inputs` at them;
   - the fibers `I.E` and `G.ext`, the fields `G.one`, `G.good`, `G.keep`, `G.added`, the erasure of step 4 and `G.diff`;
   - the endomorphism `I.L` with `G.cover₀`, `G.cover`, the tail data `I.base` and `G.enlarged`;
   - non-temperedness of the residual image: after rewriting by step 5 this is `I.F.positive sel.j`, the field of `MixedHead.Family` saying that the heads of its standard modules are not tempered;
   - the first relation: after rewriting by step 5 this is the first relation of step 7;
   - the second relation of step 7, and `G.top` for coincident labels with long distinguished block.

The conclusion is `Nonempty (MixedCase.Same c C X E ⟨sel.occ, j⟩ A)`.
