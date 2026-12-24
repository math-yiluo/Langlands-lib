# Tamagawa volumes for regular stabilization with general Galois triples

`GaloisTransfer.RegularTamagawaStatement` compares [regular stabilization](RegularStabilization.md) with the conventions of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.2–9.6, pp. 392–396. The sums include the central elements when $G$ is a torus, extending the starred convention of §9.5, p. 393. The comparison retains `GlobalTorusTateNakayamaStatement` and `TorusShaDualityStatement` as explicit hypotheses. The Hasse principle used in the obstruction is `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`, proved by `Langlands.GroupScheme.numberFieldHassePrinciple`.

The index $i$ runs over the representatives selected by a [section of the equivalence classes](RegularCoefficient.md) of [Galois elliptic triples](../GaloisTriple.md). For a representative $A$, the extension $\mathcal H$ in ${}^LG$ has a lift of each Galois element. These lifts need not form a homomorphism. The outer automorphism group in the coefficient is `A.D.Out`, computed on this extension. The two relative Tamagawa factors come from the centre coordinates of `A.D`. The comparison `ExtensionDatum.comparison` in [GaloisCoefficient](../GaloisCoefficient.md) identifies the coefficient with the coefficient dictionary on the auxiliary extension.

The rational sum and the $\kappa$-orbital integral depend only on the ambient group, its quasi-split form and the regular pair. They use `RegularSetting.torusTerm` and `RegularSetting.ordinaryKappa` from [RegularTamagawa](../RegularTamagawa.md). The stable terms and matching relations use the general `GaloisTransfer.TripleSection` and `GaloisTransfer.EndoscopicClasses`.

For both $G$ and the endoscopic groups, `RegularOrbitalData.Ono` requires [OnoVolume](../AdelicVolume.md) at each reference centralizer. In the Tamagawa convention this is the equality

$$
v_T=\tau_1(T)=
\frac{|\pi_0(\widehat T^{\Gamma_F})|}
{|\ker^1(F,\widehat T)|}.
$$

Compare Ono, *On the Tamagawa number of algebraic tori* (1963), Main Theorem, p. 68, $\tau(T)i(T)=h(T)$, and Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), (5.1.1), p. 625. The volume equality is an input for the chosen measures. It identifies the normalized integral $v_T O_a/\tau_1(T)$ with $O_a$.

The first conclusion identifies `regularTerm` with `RegularSetting.torusTerm`, the sum over stable classes of $\tau_1(T)$ times the sum of ordinary orbital integrals at the localizations of rational classes. The second identifies `Matches` with `TripleSection.OrdinaryMatches`, equation (9.3.1) with ordinary integrals on both sides. Under ordinary matching the third gives stabilization of `torusTerm` with the dictionary coefficients.

For the last conclusion `TripleSection.GroupVolumes` requires [KottwitzVolume](../AdelicVolume.md) for $G$ and each $H_i$. This specifies $v_J=\tau_1(J)$ for the ambient measures on these groups $J$. Kottwitz, *Tamagawa numbers* (1988), introduction, p. 629, gives the Tamagawa number theorem with an exclusion for factors of type $E_8$. The Lean implication assumes the volume equality for each group in question and makes no unconditional application of that theorem outside its stated scope.

Under `GroupVolumes` the coefficient is $v_G v_{H_i}^{-1}|\mathrm{Out}(H_i,s_i,\eta_i)|^{-1}$ and the stable term is $v_{H_i}$ times the sum of ordinary stable orbital integrals over classes with strongly regular image. The final implication gives the identity with these two substitutions under ordinary matching. When the measures are Tamagawa, the two volumes are $\tau(G)$ and $\tau(H_i)$.
