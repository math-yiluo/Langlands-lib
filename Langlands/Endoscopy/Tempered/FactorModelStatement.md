# Trace model for a connected endoscopic factor

`FactorModelStatement` realizes the connected character used on either ordered factor of the endoscopic test pair in the weak comparison of Arthur §6.4 and Mok §7.4. It is a consequence of the packet formula `ECR.Spectrum.connectedValue` and the trace model in `TableTraceStatement`.

For a local packet table, a parameter in its catalog and a packet at that parameter, a `TablePlace.FactorModel` exists for the connected value of that packet. Its common carrier lies in the maximum of the universes of the occurrences and their representation spaces. The integrated operators use the table Haar measure and the full test underlying the connected test. Each diagonal weight is the occurrence pairing at the Arthur element divided by the factor's own index. This retains the normalization of AGIKMS Remark D.2.2 independently on each factor. Neither stability nor the existence of matching functions follows from this trace identity.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
