# The component sequence for the relative identity component

Let $K$ be algebraically closed. Let $G$ be a smooth commutative affine group scheme over $K[[t]]$ with connected generic fibre, $H$ its smooth affine commutative relative identity component and $S$ its closed fibre. Equip the geometric points of the framed disc torsor functors $P_H,P_G$ with the topologies of their ind-scheme presentations. Use the multiplication by contracted product, given any proof of `TwistedTorsorStatement`. Assume that the stages of the presentation of $P_H$ are of finite type.

`PicardTranslationsStatement` gives separate continuity of multiplication for either model. This assertion alone needs neither finite type stages nor connectedness of the generic fibre.

`NeutralComponentsStatement` includes that assertion and gives the two exact sequences

$$1\longrightarrow S(K)/S^0(K)\xrightarrow{\delta} P_H(K)\xrightarrow{p} P_G(K)\longrightarrow 1,$$
$$S(K)/S^0(K)\xrightarrow{[\delta]} \pi_0 P_H(K)\xrightarrow{\pi_0 p} \pi_0 P_G(K)\longrightarrow 1.$$

Here the first group is finite. Reduction from integral points onto it is surjective and the map on loops is bijective. As in `NeutralCosetsStatement`, $\delta$ takes a lift over the disc to its unique generic loop in $H$ and uses this loop to frame the trivial torsor. Extension of structure group gives $p$, a quotient map. The groups in the second sequence use the connected components of the indicated spaces of geometric points. The arrow $[\delta]$ is the composite of $\delta$ with the component projection.

This is the component argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.9.1, in the generality of smooth affine models with the indicated presentations. It follows by combining the point calculation with smooth local lifting for changes of model and the open component property of ind-schemes with finite type stages.
