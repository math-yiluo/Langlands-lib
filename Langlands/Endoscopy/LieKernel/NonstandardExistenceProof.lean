import Langlands.Endoscopy.LieKernel.NonstandardExistence
import Langlands.Endoscopy.LieKernel.PairingsProof
import Langlands.Endoscopy.LieKernel.ExistenceProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.SelfDualCompatibility
import Langlands.Endoscopy.LieKernel.ToralRepsProof
import Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof
import Langlands.Endoscopy.Nonstandard.TripleFamiliesReductionProof

/-! # Compatible Fourier kernels for nonstandard triples: proof -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

namespace NonstandardExistenceProof

/-- The compatible pairings of `PairingsProof.nonstandardPairings`, the self-dual coherent
measures of `orbitMeasures` and the kernels of `KernelExistenceStatement` give
`NonstandardExistenceStatement`. -/
theorem nonstandardExistence_of_kernelExistence
    (hKer : KernelExistenceStatement.{0}) : NonstandardExistenceStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A B T dg dh ψ
  obtain ⟨B₁, B₂, hB⟩ := PairingsProof.nonstandardPairings T
  have hA := T.first.isConnectedReductive
  have hB' := T.second.isConnectedReductive
  obtain ⟨ndA, hmA⟩ := orbitMeasures A.group hA ψ B₁
  obtain ⟨ndB, hmB⟩ := orbitMeasures B.group hB' ψ B₂
  obtain ⟨mA, cA, eA⟩ := hmA dg
  obtain ⟨mB, cB, eB⟩ := hmB dh
  obtain ⟨kA, hkA, -⟩ := hKer A.group hA ψ B₁ dg mA cA
  obtain ⟨kB, hkB, -⟩ := hKer B.group hB' ψ B₂ dh mB cB
  let P : Kernel A.group ψ := ⟨B₁, dg, mA, kA⟩
  let Q : Kernel B.group ψ := ⟨B₂, dh, mB, kB⟩
  have xA : ∀ x (hx : Regular A.group x),
      CartanExponential A.group x (P.dZ x) (P.measures x hx).dh := fun x hx => (eA x hx).2
  have xB : ∀ y (hy : Regular B.group y),
      CartanExponential B.group y (Q.dZ y) (Q.measures y hy).dh := fun y hy => (eB y hy).2
  refine ⟨P, Q, rfl, rfl, ⟨hkA, hkB, ?_⟩, xA, xB⟩
  intro X hX x hx y hy
  obtain ⟨g, hg⟩ := (DiagramLieCoverTorus.mem_iff_vec A.pin X x).1 hx
  obtain ⟨h, hh⟩ := (DiagramLieCoverTorus.mem_iff_vec B.pin (T.lieMap X) y).1 hy
  obtain ⟨e, he₁, he₂⟩ := identifiedCentralizers T X hX x y g h hg hh
  have rx := (toralReps A X hX).1 x hx
  have ry := (toralReps B (T.lieMap X) (T.toralRegular_lieMap hX)).1 y hy
  have hiso : ∀ v w, Q.pairing.form (e v).val (e w).val = P.pairing.form v.val w.val := by
    intro v w
    obtain ⟨U, hU⟩ := he₁ v
    obtain ⟨V, hV⟩ := he₁ w
    exact hB g h v.val w.val (e v).val (e w).val U V hU hV ((he₂ v U).1 hU) ((he₂ w V).1 hV)
  refine ⟨e, ⟨g, h, hg, hh, fun V => ?_⟩, SelfDualCompatibility.compatibleAt P Q rx ry
    (ndA x rx) (ndB y ry) (xA x rx) (xB y ry) e hiso⟩
  obtain ⟨U, hU⟩ := he₁ V
  exact ⟨U, hU, (he₂ V U).1 hU⟩

end NonstandardExistenceProof

/-- Choose Fourier kernels with the prescribed ambient measures and compatible
self-dual Cartan measures for a nonstandard Levi triple. -/
theorem nonstandardExistence : NonstandardExistenceStatement :=
  NonstandardExistenceProof.nonstandardExistence_of_kernelExistence kernelExistence.{0}

end Langlands.Endoscopy.LieKernel
