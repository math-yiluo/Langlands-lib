# Rescaled transport of valuation apartments

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §6.1 and §6.3, describe an apartment as an equipollence class of valuations of the root datum, with translations given by real cocharacters modulo the common root kernel. In the Weil restriction comparison of Proposition 9.11.1(1), the apartment identification changes scale when the two local fields are given their own normalized valuations.

`RootValuationTransport.apartment` takes the image of the upstairs valuation class under the rescaled pullback of `WeilRestrictionValuation`. It takes compatibility on the downstairs split torus as an input. Translations intertwine under \(v \mapsto d\,\gamma(v)\), where \(d\) is the positive depth scale and \(\gamma\) compares real cocharacters. This map is surjective, so the image class is an entire translation orbit. Compatibility of the normalizer actions gives stability of the image class.

The character comparison and the evaluation pairing identify the common root kernels under \(v \mapsto d\,\gamma(v)\). Quotienting gives `translationEquiv`. The family pullback is injective and surjective onto the image class. Its inverse is `apartmentAffineEquiv`, with linear part `translationEquiv`. The normalizer and filtration comparisons on apartment points follow from the corresponding identities on families.
