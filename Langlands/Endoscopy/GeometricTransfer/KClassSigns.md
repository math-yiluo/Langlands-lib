# All signs on rational classes from the full twisted centralizer

Fix a regular model at a point of a real K-space and suppose the twist of its component has finite geometric outer order. This is a character calculation for the class separation problem in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13. It uses `KClassSubgroup` and `KRealCoordinates`.

Write $Z$ for the full twisted centralizer. `KFrame.full_multiplicative` shows that $Z$ has multiplicative type. The enclosing maximal torus exists by `RegularModel.exists_enclosingTorus`. The inclusion of $Z$ in the ambient group is closed because it represents an automorphism fixed subgroup. Hence its factorization into that torus is a closed immersion, and multiplicative type passes to closed subgroups.

The rational classes are indexed by $H=$ `classSubgroup`, a finite subgroup of $H^1(\mathbb R,Z)$. On geometric characters of $Z$ on which conjugation acts by $-1$, `classSign` restricts the phase character to $H$. Every nonidentity element of $H$ has value $-1$ under at least one such character by `real_detect`. To prove surjectivity, `surjective_of_detect` uses the annihilator correspondence for finite abelian groups. The annihilator of the image is trivial, so every character of $H$ belongs to the image.

Consequently `classSignQuotient` identifies the anti-invariant characters modulo the kernel of restriction of the phase pairing with the complex character group of $H$. This quotient has order $|H|$. The full centralizer can be disconnected. The construction does not assert that transfer factors realize every sign.
