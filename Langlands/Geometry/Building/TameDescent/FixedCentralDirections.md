# Fixed real directions from the split component of a reductive quotient

`exists_splitComponentAction` shows that any group acting on an affine
group \(Q\) over a field acts on a supplied split component
\(z : Z \to Q\), by restriction. The restriction exists by the
factorization property of the split component. Since \(z\) is a
monomorphism, the restricted maps satisfy the action laws and are
automorphisms. In the application, \(Q\) is the residue reductive group.

`FixedCentralDirectionStatement` has the following hypotheses over a
field \(k\).

- \(Q\) is a group scheme over \(k\), with no affineness hypothesis. A
  finite group \(\Theta\) acts on \(Q\) by \(\theta\), and an affine
  group scheme \(C\) represents the \(\Theta\)-fixed functor of \(Q\)
  along \(c : C \to Q\).
- \(z : Z \to Q\) is a central homomorphism from a commutative group
  scheme \(Z\). An action \(\tau\) of \(\Theta\) on \(Z\) is compatible
  with \(\theta\) through \(z\).
- \(s : S \to C\) is a maximal split torus of \(C\).
- \(i : T \to Q\) is a closed immersion from a commutative group scheme
  \(T\).
- \(f : S \to T\) and \(b : Z \to T\) satisfy \(i \circ f = c \circ s\)
  and \(i \circ b = z\). So both maps into \(Q\) factor through the
  same closed commutative subgroup \(T\).

Let \(L\) be a real linear map from the real cocharacter space
\(\mathbb{R} \otimes X_*(T)\) of \(T\) to a real vector space. Let \(w\)
be a real cocharacter of \(Z\) whose image \(L(b_* w)\) is unchanged when
\(w\) is replaced by \(\tau(t)_* w\), for every \(t\). Then
\(L(b_* w)\) lies in the image under \(L \circ f_*\) of the real
cocharacters of \(S\). In the geometric application, \(Q\) is the
residue reductive group, \(Z\) its split component and \(T\) an ambient
maximal split torus.

For an integral cocharacter \(\nu\) of \(Z\), form the orbit sum of its
\(\Theta\)-translates in \(X_*(Z)\). The orbit sum is invariant, so its
composite with \(z\) is a cocharacter of \(Q\) fixed by \(\Theta\). The
representing map \(c\) factors it through \(C\). This factored
cocharacter is central in \(C\), because \(z\) is central and \(c\) is a
monomorphism. It therefore commutes with \(S\) and factors through \(S\)
by maximality. Cancelling the closed immersion \(i\) identifies the
two resulting cocharacters of \(T\). Tensor induction extends the range
inclusion to the sum of the translates of each real cocharacter. An
invariant image equals that sum divided by the order of the finite
group, which gives the claim.

This is the linear fixed-direction step for corrected Proposition 12.4.1
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), and uses
the central-torus and fixed-group comparison of Prasad–Yu, *On finite
group actions on reductive groups and buildings*, §§1.5–1.6.
