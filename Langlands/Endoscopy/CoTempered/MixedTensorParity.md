# Good type for the replacement blocks

`MixedTensorParityStatement` supplies the good-type condition used in the mixed auxiliary construction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–137. The inputs are a realized packet case, a tensor catalog, packet coordinates, and block names satisfying `MixedKeys.TensorTraces`.

Whenever a Weil label occurs in the inducing parameter, the block with that label and lengths $(1,1)$ is fixed by conjugate duality. If the label occurs at Arthur length $n$, then the block with positive Deligne and Arthur lengths $l,m$ is of good type for the inducing group whenever
$$
n\equiv l+m-1\pmod 2.
$$
This condition includes exchanging the two special linear factors. The statement concerns inducing labels, so it makes no additional good-type assumption on the distinguished GL line.
