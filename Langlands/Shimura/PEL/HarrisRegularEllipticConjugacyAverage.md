# Conjugacy averages at regular elliptic Harris points

Let \(G_1=\{g:|\nu(g)|=1\}\) be the Harris real norm-one group, and let
\(\gamma_1\) be the representative of a regular elliptic point \(\gamma\)
on \(G_1\). The `OrbitalMeasures` data supply a centralizer Haar measure
\(\eta\) and a compatible quotient measure \(\bar\mu\) on
\(Z_{G_1}(\gamma_1)\backslash G_1\) for the Haar measure \(\mu\) on \(G_1\).
For a continuous complex function \(b\) on \(G_1\), the conjugacy integrand
\(x\mapsto b(x^{-1}\gamma_1x)\) is \(\mu\)-integrable exactly when its
descent is \(\bar\mu\)-integrable. The group integral is the centralizer
mass \(\eta(Z_{G_1}(\gamma_1))\) times the ordinary orbital integral.

The proof uses the Weil kernel which reconstructs \(\mu\) from
\(\bar\mu\). Over the coset represented by \(x\), the kernel is the image
of \(\eta\) under \(a\mapsto ax\). The quotient map sends all \(ax\) to
that coset, so evaluating the pushforward on a measurable set gives its
quotient measure times the common coset mass. The orbit function descends
continuously by the quotient topology. The regular elliptic centralizer
has finite positive Haar mass, so the pushforward equality gives the
equivalence of integrability and the scalar relation between integrals.

The factor converts the conjugacy average over the group to the ordinary
orbital integral in the matrix-coefficient argument at the start of the
proof of Lemma 3.1 in Robert E. Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Inventiones Mathematicae 108
(1992), p. 659, DOI 10.1007/BF02100620 (registered source
`kottwitz-1992-lambda-adic-simple-shimura`, PDF page 7).
