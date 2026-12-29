# A global z-extension with control of ramification of its kernel

`Langlands.Endoscopy.Global.UnramifiedZExtensionStatement` asks for a single
z-extension of a connected reductive quasi-split group scheme $G$ over a
number field $F$ such that its kernel $Z$ is unramified at every finite
place where $G$ is unramified. The quantifier over places follows the
choice of the extension. There is no exceptional set of additional places.

The two tests use [IsUnramifiedGroup](EllipticData.md) on the actual base
changes along $F \to F_v$. Each test requires quasi-splitness over $F_v$
and a split maximal torus over the fixed field of inertia. The extension
has type [ZExtension G](../../GroupScheme/ZExtension.md). Thus the sequence
$1\to Z\to H\to G\to 1$ is fppf exact with the full scheme kernel, the
inclusion of the induced torus $Z$ is closed and central, and $H$ is
connected reductive with simply connected derived group. The local
conclusion concerns $Z$. Ramification of $H$ and choices of L-embeddings
are separate questions.

## Origin

James Arthur, *A stable trace formula I. General expansions* (2002),
§4 p. 58 and §7 Lemma 7.1, especially the construction on p. 90
(source `arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
uses an induced kernel for the auxiliary extension of an elliptic
endoscopic group. In the proof of the lemma Arthur chooses a maximally
split maximal torus of the simply connected derived cover and observes
that it splits over the chosen splitting field of the quasi-split group.

This is a derived formulation of the group-theoretic choice. It drops the
endoscopic datum and strengthens [z-extension existence](../../GroupScheme/ZExtensionExistenceStatement.md)
for quasi-split groups over number fields by controlling the kernel at all
good places. A sufficient property of the chosen torus is that it splits
over every extension splitting $G$. One can then apply this property to
the inertia-fixed extension of each completion using the composite field
map from $F$.
