# Primitive components of a covector expansion

Let \(A\) be a commutative bialgebra over a perfect field \(k\) of
characteristic \(p\), and let \(K/k\) be a perfect field extension.
Consider any \(W(K)\)-linear map from the extension of the primitive
module into \(CW(K\otimes_k A)\) sending \(1\otimes x\) to the
covector obtained by extending each entry of \(x\).

* `primitiveExpansion_injective` proves injectivity when a fixed power of
  \(p\) kills the original primitives. Write an element of the kernel as
  a finite sum of simple tensors using `teichTensor_surjective`. Its
  image is the finite sum of the corresponding basis terms. Uniqueness
  of the expansion of zero forces each component on the support to vanish.
* `primitiveExpansion_preimage` assumes \(A\) finite over \(k\) and that
  zeroth entry zero implies vanishing for primitives. It takes a full
  covector whose image by the extended coproduct is the sum of its images
  by the two extended inclusions. Expand the covector along a basis and
  apply the three maps to the expansion. Subtracting gives an expansion
  of zero in the extended tensor square. Thus each component satisfies
  the primitive equation over \(k\). At position zero only finitely many
  components have a nonzero entry, so only finitely many components are
  nonzero. Their Teichmüller tensors give the required preimage.

This is an internal argument for the primitive equation of Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter III, §1.2,
printed pp. 125–126. It uses the full covector expansion with nilpotent
tails and makes no separability or finiteness assumption on the degree
of the extension.
