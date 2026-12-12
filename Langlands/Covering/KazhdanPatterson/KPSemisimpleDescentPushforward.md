# The test pushforward of the lifted semisimple descent map

`HasCoverSemisimpleDescentPushforward` gives the test pushforward of the conjugation map through the lifted slice. The source measure is the product of left Haar measure on the cover and additive Haar measure restricted to the slice domain. The target uses the same cover Haar measure.

The splitting over the open base subgroup determines the normalization of a base Haar measure by comparison with the restriction of cover Haar. Left translation carries this equality to each translated chart. In product charts the same comparison holds with the unchanged additive slice measure.

The projection formula for the lifted slice identifies the map downstairs with the ordinary semisimple descent map composed with two left translations and the slice inclusion. The ordinary pushforward restricts to that inclusion and transports through the translations. The chart transport theorem then lifts it to the cover.

The construction implements the submersion step of semisimple descent in coordinates \(1+Y\). [Wen-Wei Li, *La formule des traces pour les revêtements de groupes réductifs connexes II. Analyse harmonique locale*, §4.2](https://archive.numdam.org/articles/10.24033/asens.2178/)
