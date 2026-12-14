# Finitely supported representatives for a fixed unit

Let $S/T$ be an extension of number fields, with $T$ the fixed field of a nontrivial involutive rational automorphism $\sigma$ of $S$. Let $F$ be the prime-to-$p$ finite adeles of the rationals for $p\ne0$, and $c$ the extension of $\sigma$ to $F\otimes S$. For any $c$-fixed unit $u$, `VirtualAway.Representatives` consists of a family $b_w\in T^\times$ indexed by the away places, equal to one outside a finite set, and a single unit $z\in (F\otimes S)^\times$ satisfying
$$u_w=(1\otimes b_w)c(z)_w z_w$$
at every away place. Here $T$ maps to $S$ by the given algebra map.

This realizes the finite support required for local polarization changes in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1. The proof of `nonempty_representatives` first lifts $u^{-1}$ by the norm at almost all places. If $x$ is this lift, then $u c(x)$ represents its inverse there. Take $b_w=1$ at these places. At the remaining places descend $u$ to the fixed field and use weak approximation modulo squares. A local square in the fixed field is a conjugate product, giving $1\otimes b_w=u_w c(t_w)t_w$ for a local unit $t_w$. Patching the units and their inverses gives an adelic unit $t$ agreeing with $x$ off the exceptional set. Taking $z=t^{-1}$ gives the stated direction of the identity.
