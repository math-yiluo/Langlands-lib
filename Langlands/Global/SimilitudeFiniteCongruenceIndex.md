# Finite place factors of similitude congruence indices

A rational basis identifies an adelic tensor with finitely many finite adelic coordinates. Local evaluation separates these tensors because it separates each adelic coordinate. Replacing finitely many components of the coordinates preserves the restricted-product condition.

To insert finitely many local similitudes, use this construction for the underlying units, their inverses, and the two scalar coordinates. The inverse identities and the similitude equation then follow from local evaluation at every place.

The subgroup `finiteOrderCongruenceSubgroup` consists of finite adelic similitudes whose underlying unit and inverse unit both differ from one by an element of \(N\widehat\Lambda\), where \(\widehat\Lambda\) is the finite adelic closure of the order \(\Lambda\). For \(N>0\) its underlying set is `congruencePoints`.

The theorem `finiteOrderCongruenceSubgroup_relIndex` takes two orders \(\Lambda_1,\Lambda_2\) in the same finite-dimensional rational algebra with involution. Each order is spanned over \(\mathbf Z\) by a rational basis of the algebra. For a common level \(N>0\) and a finite set \(S\) of places outside which the completed orders agree, it proves
\[
[K_2:K_1\cap K_2]=\prod_{v\in S}[K_{2,v}:K_{1,v}\cap K_{2,v}],
\]
where \(K_i\) is the finite adelic congruence subgroup and \(K_{i,v}\) is the congruence subgroup for the completed order at \(v\). Inserting local points with identity components outside \(S\) makes evaluation from \(K_2\) onto the product of the \(K_{2,v}\) surjective. Away from \(S\), membership in \(K_2\) already gives the conditions of \(K_1\). The coset space on the left therefore identifies with the product of the local coset spaces.
