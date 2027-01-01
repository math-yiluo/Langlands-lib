# Extending a marked Levi chain

`TorusLeviExtensionStatement` concerns a chain of group schemes
\(T\xrightarrow{t}M\xrightarrow{m}P\xrightarrow{p}G\) over a field \(V\).
Here \(G\) is connected reductive, \(P\) is parabolic in \(G\), \(M\) is a rational
Levi subgroup of \(P\), and the composite is a given maximal torus embedding \(i\).
Let \(W/V\) be a field extension, with isomorphisms \(f:G_W\simeq H\) and
\(a:S\simeq T_W\). Write \(r=f\circ p_W\), \(n=m_W\), and \(s=t_W\circ a\).

The assertion keeps these specific maps. The first is parabolic, the second
is a rational Levi inclusion, and the third is a maximal torus embedding in
\(M_W\). Their composite is \(f\circ i_W\circ a\). The Levi is proper in the
ambient group over \(V\) if and only if it is proper over \(W\), where proper
means that the composite from the Levi to the ambient group is not an isomorphism.
If \(V\to W\) is bijective, all \(V\)-cocharacters of \(T\) are central in \(M\)
if and only if all \(W\)-cocharacters of \(S\) are central in \(M_W\).
The extra hypothesis in the last clause matters since extending the field can
produce new rational cocharacters.

This is an auxiliary comparison for the local copies in J. Arthur,
*A stable trace formula III. Proof of the main theorems*, §7, (7.4) on p. 98
and (7.5) on p. 99. A change of local model identifies the ambient group
and the marked torus. The intermediate parabolic and Levi must still use
the given maps to compare the copies. One can recover these maps as the
parabolic and centralizer of a common cocharacter after base change.
The two extra comparisons express properness and the cocharacter test for
ellipticity in the Levi. The statement is independent of any choice of global model.
