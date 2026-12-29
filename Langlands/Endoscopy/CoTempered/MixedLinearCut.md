# A two-block coefficient of a segment head

`MixedLinearCutStatement` formulates the general linear cut needed when exposing the positive endpoint in [AGIKMS, §7.6 step (c), p. 132 and Theorem C.4.4(2), pp. 175–176](https://arxiv.org/abs/2410.13504v3). This is a derived statement about segments over a nonarchimedean local field. The field, the segment's cuspidal data and the representations are in universe zero.

Let $\pi$ realize the irreducible head of the increasing product for $\Delta$ of length $d$ and cuspidal rank $r$. For $0<q<d$, `cuts` lists the last $d-q$ terms and then the first $q$ terms as two segments. Their ranks sum to $dr$. The statement asks for heads $X,Y$ of these two segments, respectively, together with a nonzero surjective complex linear map $f:\pi\to X\otimes Y$. For every element $z$ of the standard upper parabolic of type $((d-q)r,qr)$, with diagonal blocks $a,b$, the required identity is
$$
f(\pi(z)v)=\delta_P^{1/2}(z)\,(X(a)\otimes Y(b))f(v).
$$
The positive half modulus occurs because the domain of $f$ is the original representation and the indicated tensor action is the normalized Jacquet action.

For a centered segment $[-x,x]$ of length $2x+1>1$, the cut $q=d-1$ leaves the singleton $[x,x]$ first and $[-x,x-1]$ second. The assertion concerns the general linear coefficient alone. Relating the second factor to a specified realization in a classical group induction requires further identifications.
