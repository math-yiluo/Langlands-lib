# Enveloping derivatives of compactly supported matrix tests

`continuousOn_testFunction_of_compactJets` recovers continuity in the
topology of smooth tests supported in a fixed compact set from continuity
in every finite jet norm. Evaluations determine each finite jet, and its
highest derivative is the corresponding coordinate in the topology on
smooth tests.

`testFunctionRealDifferential` applies the real derivative in the matrix
direction \(xY\) to a compactly supported matrix test. The derivative
map and evaluation against the smooth field \(x \mapsto xY\) are
continuous linear maps on the corresponding test spaces.
`exists_testFunctionEnvelopingOperator` extends this construction to a
continuous real-linear operator for each element of the complex enveloping
algebra. The operator agrees with the given enveloping action after
restriction to the archimedean group. The proof uses the matrix derivative
formula on the open set of units and builds operators by tensor induction,
addition, scalar multiplication, and composition.
