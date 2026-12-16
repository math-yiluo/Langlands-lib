# Deciding which discrete reduction applies

The lengths `a i` are the positive integers $2a_{\rho,j}+1$ of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §5.2, pp. 99–101](https://arxiv.org/abs/2410.13504v3). A base `ρ i` labels a common Weil class. Assume the lengths over any one base are distinct and have the same parity. Assume also that the complex generator values `χ i` square to one.

`JordanOrder.alternatives` proves that at least one of the following holds.

1. Two consecutive blocks over one base have equal generator values.
2. All adjacent values differ, and some shortest block over its base has even length and value $+1$.
3. All adjacent values differ, every shortest block of even length has value $-1$, and there is a gap. Decreasing the length above this gap by two leaves it positive and strictly above every shorter length over the same base.
4. Every fiber satisfies `IsCuspidalChain`.

The tests for adjacency and minimality quantify over indices directly. In the third test the initial gap corresponds to the paper's convention $a_{\rho,0}=-1/2$, hence to a preceding length of zero. These tests determine the combinatorial possibilities. Producing packet members and embeddings in the reduction cases requires additional representation theory.

`Distinct.enumeration` orders each finite fiber by pulling back the linear order on lengths. In `chain_of_no_gap` the absence of a gap bounds a nonempty fiber's first length by two, and each increase by two. Equal parity and strict increase force each increase to equal two. Induction now gives the required length formula. The enumeration of an empty fiber satisfies the odd formula vacuously. To obtain the full result, test for equal adjacent values, then an initial even value $+1$, then a gap. Failure of the first two tests gives the generator conditions `Strong` because the values square to one.
