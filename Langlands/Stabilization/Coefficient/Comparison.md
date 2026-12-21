# Comparing the global normalizations

`MWArthurCoefficientStatement` concerns an elliptic matrix datum with [global data](Global.md), a reductive ambient model and [a diagonal Cartan](Outer.md) for the endoscopic dual. It uses the following source conventions.

* Write $i$ for Mœglin–Waldspurger (MW), *Stabilisation de la formule des traces tordue II*, VI.6.2 p. 706, recalling VI.5.1 p. 693.
* Write $\iota$ for Arthur, *The Endoscopic Classification of Representations*, (3.2.4) pp. 135–136. The finite central order $b$ is the order of the **barred** group in (3.2.2) p. 133. The outer group $O$ is the image on outer automorphisms as on pp. 130–131.
* Write $\iota_{\rm KS}$ for Kottwitz–Shelstad (KS), *Foundations of twisted endoscopy*, p. 115, with Lemma 6.4.B p. 97 for the ambient factor and p. 19 for $O$.

Put $\bar a=[\mathrm{Aut}_{\widehat G}(H):\widehat H Z(\widehat G)^\Gamma]$, $q=\bar a/|O|$ as expressed by [the index in the outer kernel](Automorphisms.md), $c_\kappa=|\pi_0(\kappa_G)|$ and $\xi$ equal to the [index of restriction](ArthurDeterminant.md). The statement asserts positivity of $k$ and all three coefficients, and
\[
 i=j^{-1}\bar a^{-1} k b^{-1},\qquad
 \iota_{\rm KS}=j i,\qquad
 \iota=\xi q i,\qquad
 q\,\iota_{\rm KS}=c_\kappa\iota.
\]
The first identity keeps the determinant of p. 706 throughout the [central cancellation](Delta.md) of pp. 706–707. The determinant is absent in the shortened expression on p. 707. The last identity isolates the change of normalization discussed by Arthur p. 136. The [measure conventions](Global.md#haar-measures) use Tamagawa measure and the covolume-one split lattice on the KS side (pp. 74–75), with the corresponding change of spectral determinant described by Arthur for his invariant quotient measure (pp. 128–129, 136).

In particular $i=\iota$ exactly when restriction is surjective and $q=1$. If $Z(\widehat G)$ is Galois-fixed and $\theta$ on the lattice of the connected fixed centre is the identity, has injective $\theta-1$, or admits the integral splitting of the [determinant statement](ArthurDeterminant.md), the conclusion specializes to
\[
 i=\iota=c_\kappa^{-1}\iota_{\rm KS}=j^{-1}\iota_{\rm KS}.
\]
This includes Arthur's principal twisted case on p. 136, where the centre of the split general linear dual has the inversion action. In the ordinary case the inclusion of the ambient centre in the endoscopic dual and the ordinary outer kernel calculation give $q=1$ even for a nontrivial Galois action.

The conditions on lifting are significant for the wider class of triplets in (3.1.3) p. 125. For example, take the split two-dimensional torus, exchange its factors and take the trivial character. The twisted centralizer of the exchange element in the dual torus is the diagonal torus. With the split extension this gives an elliptic datum. Here $q=1$ since the entire centre is fixed by Galois. But $\kappa_G$ is connected while exchange acts by inversion on the quotient by the diagonal. The [lattice calculation](Determinant.md) has $\xi=j=2$. Thus an unrestricted identification of $\pi_0(\kappa_G)$ with the full fixed group of the quotient would give a wrong factor in this example. The formal comparison uses the two indices and the lattice example concerns the exchange action.
