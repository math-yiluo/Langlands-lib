# Comparing transfer factors at a finite Levi inclusion

Arthur, *A stable trace formula I. General expansions*, §4, p. 64 and (4.2)–(4.3), motivates keeping the relative factors separate from their absolute normalizations. The comparison of summands in §10, pp. 139–140 motivates the application to transfer rows. The result below is a derived local criterion.

At a finite place $v$, `LeviBifactors P Q w` relates matching pairs for two transfer setups over the same number field. Each side has a `Bifactor` presentation. On related pairs the root terms satisfy `RootRestriction` (transport and cancellation of the extra terms), and on two related pairs the cohomological terms satisfy `PairingRestriction` (adjoint maps and agreement of classes modulo boundaries). The identifications with the relative factors of the product formulas are required only there. The relation, presentations, restrictions and identifications are inputs. In particular the structure alone does not specify a Levi embedding.

For $x\sim y$ and $a\sim b$, `relative` applies `Bifactor.leviBifactor` to obtain $P_v(x,a)=Q_v(y,b)$. Given two normalizations with local base points $c,c'$ and an adjustment $u$ on a common admissible set, define

$$t(a,b)=u.\chi(v)\,Q_v(b,c')/P_v(a,c).$$

The cocycle laws give $t(a,b)P_v(x,c)=u.\chi(v)Q_v(y,c')$. Cancellation in the group of units shows that $t$ is independent of the related pair used. No relation between $c$ and $c'$ is required. If they are related, `along_base` uses $u.\chi(v)$ directly.

`Over` requires the matching pairs selected by an orbit map to be related. Under this condition `along` gives the row identity `Reference.Adjustment.Along` with multiplier $t$. `exists_along` chooses an anchor in a nonempty row and takes $1$ for an empty row. For `Adjustment.ofBase`, the two normalization comparisons give $t(a,b)=Y'_v(b)/Y_v(a)$ for the absolute transfer factors in $\mathbb C^\times$ (the `TransferData.value` units). Thus `along_one` needs agreement of the absolute factors at just one related pair, which may lie outside the row.
