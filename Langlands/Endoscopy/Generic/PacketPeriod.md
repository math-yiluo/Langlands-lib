# Generic existence from a packet sum of cutoff periods

`PacketPeriodStatement` supplies a sufficient condition for the generic existence input of `ShelstadApplicationStatement` and `ShelstadWallStatement`. Shelstad, *Tempered endoscopy for real groups III*, p. 42, recalls the existence theorem of Kostant and Vogan used for the real packet. AGIKMS, Appendix D.1, p. 180, uses the archimedean generic packet result. The cutoff argument here is an independent analytic criterion. It does not assert that the estimates below hold for every tempered packet.

Fix a Lie group $G$ with Whittaker datum represented by $(U,\chi)$. Give $U$ a right invariant Haar measure $\mu$. Let $(R_a)_{a\in J}$ be a finite family of complex Hilbert representations of $G$. Fix continuous linear forms $L_a$ on their Hilbert spaces. For a cutoff $c$ and vector $v$ write
$$
 A_a(c,v)=\int_U c(x)\chi(x)^{-1} L_a(R_a(x)v)\,d\mu(x).
$$
The cutoffs $c_n$ are continuous functions of compact support. For each member assume a finite set $S_a$ of words in Lie algebra directions and a real constant $C_a$ such that for each smooth vector $v$ and all sufficiently large $n$,
$$
 |A_a(c_n,v)|\le C_a\sum_{X\in S_a}\|dR_a(X)v\|.
$$
The threshold may depend on $v$. The derivatives are the iterated Lie derivatives of the smooth orbit map. Suppose also for every $a$, $u\in U$ and smooth $v$ that
$$
 A_a(c_n(\,\cdot\,u^{-1}),v)-A_a(c_n,v)\longrightarrow 0.
$$
Finally suppose that for some family of smooth vectors $v_a$, the sequence $\sum_a A_a(c_n,v_a)$ does not tend to zero. No convergence of the individual sequences is required.

Then at least one $R_a$ has a nonzero $(U,\chi)$-functional continuous in the smooth vector topology. This assertion does not identify the member or claim uniqueness. The same Hilbert representations, smooth vector model and Whittaker datum can be used for the archimedean packet comparison.
