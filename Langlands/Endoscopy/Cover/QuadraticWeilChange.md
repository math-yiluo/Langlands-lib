# Changing the lift in the quadratic relative Weil extension

Let $E=F[\sqrt d]$, and write $W_u$ for the crossed product `Relative d u`
with kernel $E^\times$ and distinguished lift $j_u$ of the involution,
$j_u^2=u$. For $x\in E^\times$ with $N(x)=u/v$, `changeFlip` is the
isomorphism

$$
 W_u\longrightarrow W_v,\qquad a j_u^i\longmapsto a x^i j_v^i
 \qquad(i=0,1).
$$

This is the elementary change of section in the crossed product
`quadraticClass` used to evaluate the symmetric root cochain of Langlands
and Shelstad, *On the definition of transfer factors*, §2.5. The proof
checks the four pairs of parities. The odd-odd case uses
$x\bar x v=u$. The inverse divides the odd coordinate by $x$.
`changeFlipHomeo` gives the multiplicative homeomorphism for a nontrivially
normed base field. The modifying factor is continuous because it depends
only on the discrete sign.

`exists_changeFlip` proves the converse for every group homomorphism that
is the identity on the kernel and on parity. Read $x$ from the image of
$j_u$, square this image, and use the kernel-section decomposition to
obtain the formula on all of $W_u$.

For nonsquare $d$, assuming `LocalClasses d`, `exists_norm_ratio` uses the
order-two norm quotient to find $x$ for every pair of non-norms $u,v$.
In characteristic zero `changeFlip_inner` proves that any two witnesses
$x,y$ yield isomorphisms differing by conjugation by a kernel element.
Indeed $x/y$ has norm one, so `hilbertMap_surjective` gives
$x/y=a/\bar a$. Conjugating $y j_v$ by $a$ gives $x j_v$ and fixes every
kernel element.
