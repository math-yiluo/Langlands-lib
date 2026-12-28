# Unramified localization of global rigid cocycles

`UnramifiedLocalizationStatement` states Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.9, Proposition 3.9.1 (p. 62), attributed there to Taïbi. The global extension must represent the canonical class for the chosen embeddings and admissible tower. The local extensions are canonical, with compatible localizing maps.

Let $G$ be a connected reductive group over the number field $F$, with finite central subgroup $Z$. Fix a reductive model over the S-integers, including its generic-fiber identification. For each global rigid **cocycle** $z$, the assertion supplies a finite exceptional set containing $S$, outside which
\[
  \operatorname{loc}_v(z)\in
  \operatorname{im}\left(
    Z^1(\Gamma_v/I_v,G(O_{F_v^u}))\longrightarrow
    Z^1(u_v\to W_v,Z\to G)/B^1(\Gamma_v,Z)
  \right).
\]
Only finite places occur in the quantifier since there are finitely many infinite places. `unramifiedPoints` uses the same model at every place outside $S$. `unramifiedInflation` pulls a cocycle back through the Galois quotient and the local gerbe projection. Equality in the target allows a change by a coboundary in $Z$. The stronger control on representatives is essential here. An assertion about the image in local rigid cohomology alone would allow coboundaries from all of $G$.
