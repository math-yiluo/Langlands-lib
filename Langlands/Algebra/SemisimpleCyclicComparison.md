# Comparing cyclic semisimple modules with commutative endomorphism ring

`CyclicModel` records a cyclic vector and commutativity of the linear centralizer of an algebra action. Over a semisimple ring, `CyclicModel.exists_equiv` compares this representation with another of the same finite dimension. It suffices that every element annihilating the second also annihilates the first.

The underlying embedding argument works for an Artinian source. Choose a module map $f$ with minimal kernel. By splitting its image and kernel, choose $h$ with $fhf=f$. For any other map $g$, the kernel of $f+g-fhg$ lies in the kernel of $f$, as is seen by applying $fh$. Minimality forces equality. On the kernel of $f$ this gives $g=fhg$. But $hf$ commutes with $hg$, so $fhg=fhfhg$ vanishes there. Thus every map to the second module kills the kernel.

Evaluation at the cyclic vector is surjective from the regular module. Take a linear section $s$ and let $x$ lie in the minimal kernel. Each map sending $x$ to $s(x)y$ for fixed $y$ in the second module kills $x$, so $s(x)$ annihilates the second module. Applying the annihilator condition at the cyclic vector gives $x=0$. The embedding is therefore injective, and in equal finite dimensions it is invertible.
