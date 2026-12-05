# Tamely ramified descent of Moy–Prasad groups

## Statement proved

`Langlands.Geometry.Building.moyPrasadTameDescent.{u}` proves `MoyPrasadTameDescentStatement.{u}` from the module `Langlands.Geometry.Building.TameDescent.MoyPrasadDescent`. This is KP Proposition 12.9.4, including the smooth-model clause; see Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), printed pp. 464–465 (PDF pp. 495–496). The Markdown page of that module explains the statement in detail. In brief, it says the following.

**Setting.** Let \(F\) be a nonarchimedean local field, \(K=F^{ur}\), and \(L\subseteq F^{sep}\) a finite Galois extension of \(K\) that is tamely ramified (`IsTamelyRamifiedOverUnramifiedClosure F L`). Put \(\Theta=\operatorname{Gal}(L/K)\). Let \(G\) be a connected reductive \(K\)-group and \(H=R_{L/K}(G_L)\) (`tameWeilGroup F L G`). Let \(\theta:\Theta\to\operatorname{Aut}H\) and \(c:G\to H\) satisfy `IsFixedPointRepresentation θ c`. On \(K\)-points, \(\theta(\sigma)\) is conjugation of coefficients by \(\sigma\) on \(H(K)=G(L)\), and \(c\) is the inclusion \(G(K)\subseteq G(L)\).

**Building data.** Let \(B_G\), \(B_H\) be building data over \(K\) whose centralizers of maximal split tori \(S\), \(S_H\) are tori. Let \(\rho\) be an action of \(\Theta\) on the reduced building of \(H\) satisfying `IsThetaBuildingAction`, and \(\iota\) a map of reduced buildings satisfying `IsFixedPointEmbedding BG BH c ρ ι`. Let \(h\in H(K)\), \(f_0:S\to S_H\) and an affine map \(a:A(S)\to A(S_H)\) satisfy \(h\,f_0(s)\,h^{-1}=c(s)\) and \(\iota(y)=h\cdot a(y)\).

**Depth hypotheses.** Let \(f:X^*(S)\to\tilde{\mathbb R}\) (`DepthIndex`) be concave (`IsDepthConcave`) with \(f(0)>0\). Write \(F_f(b)=f(b\circ f_0)\) for characters \(b\) of \(S_H\). Let \(x\in A(S)\) and \(Y=h\,H(K)_{a(x),F_f}\,h^{-1}\).

**Conclusions.**

1. *Groups.* `IsFixedPointDescent F θ c (BG.depthMoyPrasad hZG x f) Y` holds: \(Y\) is stable under every \(\theta(t)\), \(t\in\Theta\), and \(G(K)_{x,f}=c^{-1}(Y)\).
2. *Models.* If moreover \(f(b)\neq\infty\) for every relative root \(b\) of \(S\) in \(G\) and for \(b=0\), then `HasFixedPointModel F θ c (BG.depthMoyPrasad hZG x f) Y` holds. There is a smooth model of \(H\) over \(\mathcal O_K\) whose group of integral points is \(Y\). For every smooth model \(\mathcal H\) of \(H\) with \(\mathcal H(\mathcal O_K)=Y\), the action \(\theta\) extends to an action of \(\Theta\) on \(\mathcal H\). There are also a smooth model \(\mathcal G\) of \(G\) with \(\mathcal G(\mathcal O_K)=G(K)_{x,f}\) and a homomorphism \(\mathcal G\to\mathcal H\) extending \(c\) that represents the fixed points \(\mathcal H^\Theta\).

## Proof

The proof is the application of two results in the Library.

- `moyPrasadTameDescentReduction` in `Langlands.Geometry.Building.TameDescent.MoyPrasadDescentReduction` proves `MoyPrasadTameDescentReductionStatement`: `FixedPointMoyPrasadStatement` implies `MoyPrasadTameDescentStatement`. It checks the hypotheses of KP Proposition 12.8.5 for \(\operatorname{Gal}(L/K)\) acting on \(R_{L/K}(G_L)\) and then applies that proposition. These hypotheses are cyclicity and tameness of the Galois group, connected reductivity, centrality of central split tori, stability of the split torus, surjectivity and Galois transitivity of root restriction, and the torus filtration equality at \(f(0)\). Its Markdown page describes each step.
- `fixedPointMoyPrasad` in `Langlands.Geometry.Building.TameDescent.MoyPrasadDescentProof` proves `FixedPointMoyPrasadStatement`, which is KP Proposition 12.8.5 over \(F^{ur}\) for a finite cyclic group of order prime to the residue characteristic.

`moyPrasadTameDescent` applies the first theorem to the second. The theorem adds no hypothesis to the published statement and keeps its universe parameter.
