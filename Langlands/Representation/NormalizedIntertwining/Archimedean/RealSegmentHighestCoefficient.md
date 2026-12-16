# Extracting the leading coefficient of a tensor lift

Let $E,F$ be matrix unit actions on complex vector spaces $W,V$. `tensorAction` is the sum of the two actions on $W\otimes V$. For a subspace $U\subseteq W$ write `firstIn U V` for the image of $U\otimes V$. The linear map `leadingMap p V` sends $w\otimes v$ to $p(w)v$.

## The first factor

`HighestStep.exists_leading` starts with a nonzero highest vector $x$ of weight $\mu$ in $W$. It gives $U$ containing $x$ and a linear functional $p$ with $p(x)\ne0$ and `Leading E U p`. This last property means that every strictly lower triangular matrix unit carries $U$ into $U\cap\ker p$.

Take $D=\sum_i iE_{ii}$ and $c=\sum_i i\mu_i$. The sum $U$ of the eigenspaces of $D$ at $c+d$ for nonnegative integers $d$ contains $x$. The analogous sum $T$ for positive $d$ misses $x$ by independence of eigenspaces. The bracket relations give $[D,E_{ab}]=(a-b)E_{ab}$, so $E_{ab}U\subseteq T$ for $a>b$. The dual separation lemma `Submodule.exists_dual_map_eq_bot_of_notMem` supplies $p$ killing $T$ and nonzero at $x$.

## A lift with prescribed leading coefficient

`HighestStep.realSegmentHighestCoefficient` assumes `Leading E U p` and an equivariant insertion $M_i:V\to Z$ with target operators $G$ as in `RealSegmentHighestInsertion`. Let $t\in\operatorname{im}(U\otimes V)$ satisfy the highest weight equations at $\mu$, and write $v$ for its image by `leadingMap p V`. At a coordinate $k$, assume that the gaps $d_i=\mu_i-\mu_k+k-i-1$ and $d_i+1$ are nonzero for $i<k$. For each such $i$ require either $M_i v=0$ or $F_{li}v=0$ for all $l>i$. Then there is a tensor in the image of $U\otimes Z$ satisfying the highest weight equations at $\mu+\epsilon_k$ with leading coefficient $c' M_k v$ for some nonzero scalar $c'$.

The proof checks the matrix brackets and insertion identity on pure tensors and uses `highest_insertStep`. The lower operators preserve `firstIn` and commute there with `leadingMap` by the hypothesis on $p$. Consequently the recursion and the insertion project to the same operations on $V$. The coefficient formula follows from `realSegmentHighestInsertion`. In particular the new tensor is nonzero whenever $M_k v\ne0$.
