# Finite translations of a joint covering test

`kpJointArchFactor` evaluates a single joint function at the infinite
coordinates selected by the matching operators. The scalar weights of these
operators belong to `kpJointWeights`. A finite local embedding projects
to a restricted product supported at one finite place, so translating by its
inverse leaves `kpJointArchFactor` unchanged.

`kpJointFiniteData.cover_insert` identifies the test obtained by ordered
insertions into the finite factors with ordered insertion into the full
adelic test. It allows arbitrary measured translation parameters and
weights. `cover_word` specializes the formula to the corner tests of
`kpJointWordCover` in rank two with cocycle parameter zero.

The proof first commutes extension by the infinite weights with the
successive updates of finite coordinates. `kpTraceInsertWordAt.tensor`
then computes the updated restricted tensor using the coefficient and
tail laws from `kpJointFiniteData.weights`. Finally,
`kpTraceInsertWord.mul_invariant` pulls the unchanged archimedean factor
through each integral. This argument needs no product decomposition of
the joint function at infinity.
