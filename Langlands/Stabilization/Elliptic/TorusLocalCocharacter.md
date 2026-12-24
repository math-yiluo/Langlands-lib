# Local evaluation of a cocharacter over an intermediate field

Let \(F\) be a number field, \(T/F\) a torus, \(F\subseteq E\subseteq K=\overline F\) a tower of fields and \(L/F\) an extension. Write \(M=\overline L\) and choose an \(F\)-embedding \(j:K\to M\). The comparison concerns a cocharacter \(x\) of \(T_E\) and a unit \(u\in M^\times\). There is no splitting hypothesis on \(E\).

`evalOn` evaluates a cocharacter at a unit in an overfield using `WeilGm.cocharacterValue`. `evalTop` takes the cocharacter and unit over the same field. `evalTop_towerExtension` restates `cocharacterValue_towerExtension` in this notation. The restriction of \(j\) to \(E\) gives the algebra structure used in `atEmbeddingValue` to evaluate \(x(u)\) as an element of \(T(M)\).

`LocalTorusComparison.pointEquiv_value` identifies the image of this value under `pointEquiv` with the value of the cocharacter obtained by extending \(x\) to \(K\) and applying `chart` to pass to \((T_L)_M\). This is the comparison between evaluating a global representative at a local unit and evaluating its local image.

The proof first works over a common overfield \(P\) of \(E\) and \(L\) over \(F\). The isomorphism between \(T_P\) and \((T_L)_P\) transports cocharacters. By `cocharacterValue_towerIso`, projecting a value back to \(T(P)\) transports its cocharacter by the inverse isomorphism. The lattice equivalences cancel, and `cocharacterValue_towerExtension` gives the original evaluation. Finally take \(P=M\) and use `Cover.towerExtension_towerExtension` to replace extension from \(E\) to \(M\) by successive extensions through \(K\). The resulting transports on points and cocharacters are the ones defined in `LocalTorusTransport`.
