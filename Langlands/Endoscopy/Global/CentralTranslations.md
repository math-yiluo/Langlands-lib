# Translation by compatible central elements

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.2.1 (2), p. 443, give the following rule for the split
centres at the real place. If $g$ transfers $f$, the functions
\[
  x\longmapsto f(a x),\qquad y\longmapsto\lambda_{A,1}(u)g(u y)
\]
still match for corresponding $a,u$. The multiplier there is the
character coming from the projection of $-b$ and restricts to the
auxiliary character on the split kernel. We use the ordinary case with
the auxiliary group of Arthur, *A stable trace formula I*, §4, p. 58.

`TransferSetup.CentralComparison` allows a specified subgroup of the
auxiliary centre at each place. Its elements have central images in
all source components. Their compatibility with projection is expressed
through an admissible torus and stable conjugacy in the quasi-split inner
form, omitting the regularity condition used for orbital matching.
The multiplier is a character on the specified subgroup, required to agree
with the extended character on the intersection with the prescribed
central torus. On that intersection `cancel` proves that the compensated
action on tests has scalar the inverse of the projected source character.
The comparison subgroups, the multipliers and the local translation laws
are inputs. In particular the cited real split-centre formula does not
supply these inputs for arbitrary subgroups or all places.

`PlaceTests.Translation` specifies linear operators by evaluation,
including the product of multipliers on joint smooth tests at infinity.
Outside a finite set the translating elements belong to the levels and
the scalar is one. To prove preservation of the reference tests we move
an argument into the level by the prescribed central subgroup whenever
possible, and use vanishing off its product with the level otherwise.

`TransferData.CentralTranslations` takes preservation of the ordinary
orbital kernel and the classical local matching laws as hypotheses.
Given `TransferData.Hypotheses`, a stable-null test matches zero, so
its translate also matches zero and is stable-null. This gives descent
on the target. `atPlaces` and `adelic` then apply tensor transport,
including passage to the direct limit. `transposeAt` and `transpose`
give the dual formula on linear functionals of the stable quotients,
with the compensating character on the auxiliary side.
