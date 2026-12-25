# Good parity from infinitesimal containment

`starOrdinaryGood` proves `StarOrdinaryGoodStatement`, a derived step for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.1–7.5. The theorem has the hypotheses and the universe parameters of the statement. It uses `InitialSupportStatement` only through its first conjunct, the containment of diagonal weights, and uses `InitialParityStatement` once, to transfer parity. Below, `B` is the packet table `L.table G.extension` and `weights` is `InitialSupport.weights A.M`. This is the multiset of constituents, on the norm diagonal, of the field models `A.M.rep b` of all blocks `b` of a key.

## Diagonal containment

The duality of the Jacquet swap `M.D` is the duality `U.J` of the Aubert family (`M.dual`). So `M.action` is a `JacquetHead.Action` of `U.J` and the permutation `M.perm`. For every key, the needed isomorphism of its Weil group with the Weil subgroup of `A.P` comes from `Z.coordinates` after rewriting with the equality of places in `c.inRange`. The first conjunct of `InitialSupportStatement` then applies to `S`, `A.M`, `U.J`, `M.perm`, the segment parameters `A.E.segment`, the cuspidal trace and the presentations `L.presents`. Take a table occurrence `σ`, a tempered key `y` with occurrence `j` and a half multisegment `m`. If there is a standard module with inducing code `M.perm.symm σ.code`, multisegment `m` and tempered support `⟨(B.P y).group, (B.packet y).label j⟩`, the conjunct gives `weights y ≤ weights σ.key`.

## Passage to the original tempered key

Take `σ = M.D.occ`. Its key is the original tempered key of the assigned Aubert row `M.D.row`, which has no bad blocks (`M.D.good`). Its occurrence corresponds to the inducing occurrence `c.T.inducingOcc`. `JacquetHead.preimage`, applied to `M.action`, `M.D.assigned` and `c.T.inducingOcc`, gives `M.perm.symm M.D.occ.code = initialInducingCode c`.

The marked realization gives `c.mark.hnt.standard₀`, the standard module of `π₀` with multisegment `c.mark.hnt.m₀`. Rewriting its inducing representation by `c.T.inducing` turns it into a standard module for `initialInducingCode c`. Its tempered support is transported along `c.mark.ordinary.group` and `c.mark.ordinary.label`. This gives `InitialLanglands.Standard S (initialInducingCode c) c.mark.hnt.m₀ ⟨(B.P k).group, (B.packet k).label c.mark.ordinary.occ⟩` for the ordinary key `k = c.mark.ordinary.key`, which is tempered by `c.mark.ordinary.temp`. The diagonal containment for this standard module is the second conclusion, `weights k ≤ weights M.D.occ.key`.

## Degree parity test

By definition, the original tempered key has the degree of the residual key `c.pres.residual`. By `c.T.degree₀` this is the degree `n` of the parameter `φπ₀` of the star data. Apply `Realizes.degree_eq` to the decomposition `c.mark.ordinary.decomposes` of `φπ₀`. It shows that `n` is the degree of `k` plus the total degree of the paired part. By `degree_paired` the paired part's degree is twice the total degree of the segments. So the two keys have the same degree modulo 2. They also lie in the same family (`c.mark.ordinary.same`). So for every block `b`, the `good` field of `TensorCatalog.catalogConditions` gives `B.C.goodType (B.P M.D.occ.key).group b ↔ B.C.goodType (B.P k).group b`.

## No bad blocks

Suppose a block `d` lies in the bad multiset of `k`. Then it is one of the blocks of `k`.

The private lemma `StarOrdinaryGood.nonempty` shows that a continuous matrix representation of positive dimension has a nonzero multiset of constituents. If the multiset were zero, every count in `weilConstituents_count` would vanish, so every exact coefficient would vanish. Then `weilExactTrace_coefficients` at the identity would make the trace of the identity matrix zero. The lemma applies to the diagonal restriction of `A.M.rep d`, which has the positive dimension `lDim d * arthurDim d` and is continuous by `diagonalWeil_continuous`. So `d` has a diagonal constituent `ρ`.

Then `ρ` lies in `weights k`, so by the containment it lies in the diagonal constituents of some block `b` of the original key. That key has no bad blocks, so `b` is one of its good blocks and has good type for its group.

The two keys are tempered, so the presentations `L.presents` give Arthur dimension one to `b` and to `d`. By `A.M.good`, the good type of `b` is the parity of `A.M.rep b` with the sign `A.M.sign` of the group of the original key. `InitialParityStatement`, applied to `A.M` and the swaps of Arthur length-one entries, transfers this parity along `ρ` to `A.M.rep d`. By `A.M.good` again, `d` has good type for the group of the original key. By the degree parity test, `d` then has good type for the group of `k`. This contradicts the field `other` of the parameter of `k`, which excludes good type for bad blocks. Hence the bad multiset of `k` is empty.
