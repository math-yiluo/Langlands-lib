# Ordinary transfer for a real or complex torus

`Arch.TorusTransferStatement` specializes the ordinary product of
Langlands–Shelstad (1987), §§3.2–3.7, to the sign pairings and the local
modulus in [ArchFactors](ArchFactors.md). It uses the same identity
embedding of the endoscopic torus and the same rootless geometric data
as [Torus](Torus.md). The base field is isomorphic to either $\mathbb R$
or $\mathbb C$ and $K$ is a separable closure.

## The character

Fix the common inclusion $j$ of the dual torus. Assume the two dual
splittings act through the action on the geometric lattices. In the
matrix coordinates of the Weil sections the unique comparison cocycle
$c$ is specified by
$$s_H(w)=j(c(w))s_0(w).$$
This is the order of the embeddings in §3.5. In particular the character
is $\langle c,t\rangle$, without inversion. The assertion holds for any
supplied `IsTorusPairing`. For the character attached to $\xi$ take the
Weil group and the Langlands correspondence for the torus. The formal
pairing laws alone do not characterize that correspondence.

## The five terms

For the geometric maximal torus of the torus $G$ and a matching point
$t$, use the product in §3.7 normalized at the identity. The assertion is
$$
\Delta_I=\Delta_{II}=\Delta_{III_1}=\Delta_{IV}=1,\qquad
\Delta_{III_2}(t)=\Delta_0(t)=\langle c,t\rangle,
\qquad \frac{\Delta_0(t)}{\Delta_0(t')}=\langle c,t/t'\rangle.
$$
The first and third terms use `Arch.deltaI` and `Arch.deltaIIIOne`,
including the inverse sign pairing in §3.4. They take the value one by
definition if the corresponding witness is absent. This computation of
the total functions does not assert existence of a splitting cocycle.
The term of §3.6 is `deltaIVOf` raised to `Arch.placePower F`, so it
includes the square of the usual modulus over $\mathbb C$. The other
terms use the empty roots of the torus and the two fixed sections.
