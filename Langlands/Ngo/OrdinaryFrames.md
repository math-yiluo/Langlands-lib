# Transferred frames and the stabilizer of κ

`OrdinaryFramesStatement` isolates a step in interpreting the local character of Ngô §§1.9–1.11. Work over the separable closure chosen for the ambient orbit. An endoscopic lift consists of a frame of the reducing torsor and a Cartan lift of the generic endoscopic parameter in that frame. One such lift exists. After transfer, the outer frames together with their Cartan coordinates are related by elements of the extended Weyl group fixing the given dual point $\kappa$.

The same stabilizer controls Galois transport. For each lift and each field automorphism over the local field, one element changes the outer frame by its based component and the twisted Cartan lift by the inverse Weyl translation in the original frame. This is the convention used by `ToralTwist.Weyl.moveLift`. The statement gives a witness for each automorphism separately. The lattice and cup product comparisons are separate steps.
