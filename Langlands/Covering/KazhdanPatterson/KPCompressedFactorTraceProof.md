# Computing the trace using a translated occurrence

`kpCompressedFactorTrace` proves `KPCompressedFactorTraceStatement` by factoring the idempotent through the space of the given occurrence. The argument works for commuting actions and does not use a tensor product realization.

Write $σ,π$ for the actions on $E$ and $j:F\to E$ for the nonzero intertwiner from $τ$ to $σ$. If a bounded operator $D$ kills every $π(g)j(F)$, the intersection of the kernels of $Dπ(g)σ(h)$ is closed, invariant under both groups and contains $j(F)$. Joint irreducibility forces the intersection to be all of $E$. Hence $D=0$.

Apply this observation to $Q$ to choose $b$ with $T=Qπ(b)j\ne0$. Then $QT=T$ and $T$ intertwines $τ$ and $σ$. The adjoint intertwines in reverse by unitarity, so the bounded Schur lemma gives $T^*T=cI$ with $c\ne0$ by the norm identity. Thus $L=c^{-1}T^*$ satisfies $LT=I$.

The scalar compression hypothesis gives $Qπ(g)T=c_gT$. It follows that $TLQ-Q$ kills all translates of $T(F)$, so the initial observation applied to $T$ gives $TLQ=Q$. As $X$ commutes with $Q$ and $π$ and satisfies $Xj=jY$, one has $XT=TY$. For each $B$ with $QB=B$ this gives $XB=TYLB$, a trace-class operator. At $B=Q$, rectangular cyclicity via `operatorTraceCyclicity` gives trace $\operatorname{tr}(YLQT)=\operatorname{tr}(Y)$.
