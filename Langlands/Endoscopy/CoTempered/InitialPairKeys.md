# Two equal blocks in the bounded tempered table

`InitialPairKeysStatement` constructs the two keys needed for a paired
insertion or deletion in the packet comparison. The motivating example
is the addition of two copies of the length-one block in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Lemma 7.2.2(3), printed pp. 123–124,
used in §7.3. The derived statement allows any good tempered block.

Assume [StarCatalogKeyStatement](StarCatalogKey.md) and its assembly,
direct sum, parity matrix and index parameter inputs. Use a tensor
catalog with packet coordinates, ordinary determinant compatibility,
[StandardRange](GoodPartKeys.md), parameter presentations at every key
and bijective packet pairings at tempered keys of degree at most $N$.

* Given a good tempered occurrence $x$ and a block $c$ of good type
  there with Arthur dimension one, adjoining two copies gives a good
  tempered occurrence $y$ provided the new degree is at most $N$.
* Given $y$ in that range and two copies of $c$ in its catalog multiset,
  there exists a good tempered occurrence $x$ after deleting those copies.

In each direction `InitialPairKeys.Pair` gives the common family, the
increase $2\dim c$ in standard degree, the exact multiset equality, and
good type and conjugate self-duality of $c$ at the target. It supplies a
one-factor presentation of the target with residual key that of $x$,
except when $x$ is on the split degree-zero group and $\dim c=1$. In
that case it identifies the target as the split plane. The conclusion
selects occurrences without specifying which constituent of induction
corresponds to either one.
