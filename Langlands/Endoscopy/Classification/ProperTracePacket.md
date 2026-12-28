# Constructing the packet from proper word traces

This construction uses [component induction](ComponentInductionProof.md) and the [opposite-component calculation](WordDeterminant.md) for the normalized distributions of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §§1.6 and 1.10](https://arxiv.org/abs/2410.13504v3). It isolates a distributional part of the local construction for parameters admitting a positive presentation.

## Supported data and uniqueness

Fix a local table and a key $x$. Let $F(s,f)$ be prescribed values on the allowed tests. `PacketValues` asks a paired packet $Q$ at that key to have these normalized distributions. In the full even orthogonal case it also asks for zero on tests supported on component $D(s)+1$. Values of $F$ outside the allowed tests are immaterial.

Two packets satisfying these conditions agree on all tests. In the even orthogonal case split each test into its two components and use the character additivity of the split. In all other cases every test is allowed. `PacketValues.unique` then applies packet determination to obtain an occurrence bijection respecting the label and the full character. For fixed transfer choices, `ecr1` and `ecr2` give the respective endoscopic identities provided the principal and ordered matching values agree with $F$. The connected tests in the principal comparison satisfy the support condition at zero.

## Construction and comparison of presentations

`LiftedTraces` concerns one presentation $p$ with positive length. It requires descent for the operators, finite constituent lists with splittings, and signed reflection pairs when the group is full even orthogonal. For each allowed $(s,f)$ it requires a word $w$ with component class $[s+s_\psi]$ and normalized trace $F(s,f)$. The word may depend on both $s$ and $f$. These are assumptions on the operators, residual packet and comparison data. No agreement between $Q$ and the proposed packet at $x$ is required.

Descent and the lists give a component action. On marking its eigenspaces one obtains a packet. For an allowed test, `Models.word_value` evaluates the action on the word in the hypothesis. For a complementary test, take any lift of the required class. Its determinant is $D(s)$ because the determinant descends and $D(s_\psi)=0$. Signed pairs cancel the trace. This proves `values` for every such marking and gives `exists_packet`.

`identify` applies uniqueness to match the marked packet with any packet realizing the same supported data and complementary vanishing. The marked summands restrict to the residual characters. This compares different proper presentations through a common $F$ even when labels repeat. In `all_words`, transport of the distribution by the resulting bijection gives the normalized trace on **every** word and test, since shifting twice cancels. The construction needs neither a balance bound nor an identity parabolic comparison. It leaves the hypotheses on the proper inductions and the transfer values to be proved, and gives no scalar assertion on arbitrary embeddings of isomorphic summands.
