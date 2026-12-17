# Proof of the cyclic norm criterion

`Langlands.Ngo.Counting.loopNorm` proves `LoopNormStatement`. The argument supplies the norm calculation for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.4–5, pp. 143–144.

The proof first expands the recursion for `frobeniusNorm`. This gives functoriality under equivariant homomorphisms (`frobeniusNorm_map`), the concatenation formula $N_{m+n}(a)=N_m(a)\sigma^m(N_n(a))$ (`frobeniusNorm_add`), and periodicity $\sigma^n(a)=a$ when $N_n(a)=1$ (`periodic_of_frobeniusNorm`), by comparing two expansions of $N_{n+1}$. It also gives multiplicativity and $N_n(d/\sigma(d))=d/\sigma^n(d)$. On the coinvariant side, `twistClass_eq_one_iff` says that the class of $p$ is trivial exactly when $p=d/s(d)$ for some $d$, and `twistClass_apply` gives $[s(p)]=[p]$. These five lemmas are public and are used by other modules.

For a torsion class choose $m>0$ and $q$ with $p^m=q/s(q)$. Multiply periods of $p$ and $q$ to get a common period $r$. Then $N_{rm}(p)=N_r(p)^m=N_r(q/s(q))=1$. Lift $p$ to $a$ and solve $N_{rm}(a)\sigma^{rm}(d)=d$ in the kernel. Dividing $a$ by $d/\sigma(d)$ gives the claimed lift. Conversely, `twistClass_apply` gives $[N_i(p)]=[p]^i$, so $N_n(p)=1$ with $n>0$ makes the class of $p$ torsion.

For the last equivalence lift a witness $q$ for triviality to $b$. Apply the Lang hypothesis at one to the error $a/(b/\sigma(b))$. Multiplying $b$ by the solution gives a coboundary witness, whose periodicity follows from the norm formula. The converse follows by mapping that witness to the quotient.
