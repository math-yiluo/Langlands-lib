# Character globalization for finite central covers of `GL_r`

In Li’s proof of Théorème 4.3.2, local character densities at semisimple elements suffice to obtain a global character function. The closure of a conjugacy class contains a semisimple element, so conjugates of the semisimple neighbourhoods cover the group.

The projection of a locally split cover by roots of unity is closed and surjective. The image of a conjugacy-class closure is therefore closed and contains the corresponding conjugacy class in `GL_r`. Applying the orbit closure theorem for the identity field automorphism gives a point in this image whose adjoint action on the matrix algebra is semisimple.

The predicate `HasSemisimpleCoverCharacterDensities` packages local densities at all such lifts, local constancy near the points over regular semisimple elements, and a bound on the discriminant-weighted norm in each local neighbourhood. The theorem `characterFunction_of_semisimple_cover_neighborhoods` glues these densities using conjugation and second countability. Local constancy identifies the glued function with the character value at each regular point. Uniqueness and conjugacy invariance of that value identify its norm on a conjugated neighbourhood with the local norm, and conjugacy invariance of the Weyl discriminant transfers the bound. The resulting single function represents the distribution for every Haar measure.

Reference. Wen-Wei Li, *La formule des traces pour les revêtements de groupes réductifs connexes II. Analyse harmonique locale*, Annales scientifiques de l’École normale supérieure 45 (2012), Théorème 4.3.2 and Corollaire 4.3.3. [Publisher record](https://archive.numdam.org/articles/10.24033/asens.2178/)
