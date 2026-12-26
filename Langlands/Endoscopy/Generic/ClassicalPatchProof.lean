import Langlands.Endoscopy.Generic.ClassicalPatch
import Langlands.Endoscopy.Generic.ClassicalSectionProof
import Langlands.Endoscopy.Generic.FramedPatchProof
import Langlands.Endoscopy.Generic.EvenActionProof
import Langlands.Endoscopy.Generic.UnitaryActionProof
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Mathlib.Analysis.Matrix.Normed

/-! # A single Haar normalization for the classical patches -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open Filter MulAction MeasureTheory MeasureTheory.Measure Tempered HarmonicAnalysis
open Tempered.TraceCartan QuasiSplitUnitary

private theorem matrixOrbitPatch {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CharZero F] [CompleteSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    (G : Subgroup Aˣ) (Y : Submodule F A) [MulAction G Y] (k dim : ℕ)
    (hact : ∀ (g : G) (x : Y), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (hunimod : ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
      μ.IsMulRightInvariant)
    (hsec : ∀ x : Y, IsNilpotent x.val → x.val ^ k ≠ 0 →
      (∃ D : Y →ₗ[F] Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
        Module.finrank F (LinearMap.range D) = dim) ∧
      ∃ s : Y → G, s x = 1 ∧ ContinuousAt s x ∧
        ∀ᶠ y in 𝓝 x, y ∈ orbit G x → s y • x = y) :
    MatrixOrbitPatch G Y k dim := by
  intro _ _ μ _ _ _ dY _ e he h1 hrep
  let : CompleteSpace A := FiniteDimensional.complete F A
  let : CompleteSpace Y := FiniteDimensional.complete F Y
  let : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  let := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨M,hmc,hmo,_⟩ := CompactOpenExhaustion.exists_superset (∅ : Set Y) isCompact_empty
  have : μ.IsMulRightInvariant := hunimod μ
  let i := Y.subtypeL
  let ρ : G →* A := (Units.coeHom _).comp G.subtype
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  obtain ⟨c,hc,U,hu,_,hchart⟩ := exponentialHaar μ dY i ρ e M hi he h1 hrep hmo hmc
  have hμ : (c • μ).IsHaarMeasure := IsHaarMeasure.nnreal_smul μ hc.ne'
  refine ⟨c,hc,hμ,⟨U,hu,fun V hv ho hc => (hchart V hv ho hc).2⟩,?_⟩
  intro x hn hx
  obtain ⟨⟨D,hD,hr⟩,hs⟩ := hsec x hn hx
  refine ⟨D,hD,hr,?_⟩
  intro L R J _ _ _ db _ C w hlo hlc hR hC hcomm
  have hker : C.range = LinearMap.ker D := by
    ext z
    rw [← hcomm,LinearMap.mem_ker,Subtype.ext_iff,hD]
    change z.val * x.val = x.val * z.val ↔ x.val * z.val - z.val * x.val = 0
    rw [sub_eq_zero,eq_comm]
  rw [← hr]
  exact framedPatch (c • μ) dY db i ρ e x D L R C w hi he h1 hrep hn (fun g => hact g x)
    hD hs hlo hlc hR hC hker ⟨U,hu,fun V hv ho hc => (hchart V hv ho hc).1⟩

open scoped Matrix.Norms.Operator in
theorem classicalPatch : ClassicalPatchStatement := by
  intro F _ _ _ _ _
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  constructor
  · intro m d
    let := evenLinearAdjoint m d
    intro mG bG μ hμ mY bY dY hY
    obtain ⟨_,_,_,_,_,hun⟩ := evenAction F m d
    exact @matrixOrbitPatch F _ _ _ _ _ _ _ _ _ _ (evenPoints m d)
      (EvenOrthogonal.lieSpace m d) _ (2*m) (2*m*(m+1)) (fun _ _ => rfl)
      @hun ((classicalSection F).1 m d) mG bG μ hμ mY bY dY hY
  · intro a _ n
    let := LocalField.FiniteExtension.normedField F (Extension a)
    let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    let : CompleteSpace (Extension a) := FiniteDimensional.complete F (Extension a)
    let := unitaryLinearAdjoint a (n+1)
    intro mG bG μ hμ mY bY dY hY
    obtain ⟨_,_,_,_,_,hun⟩ := unitaryAction F a (n+1)
    exact @matrixOrbitPatch F _ _ _ _ _ _ _ _ _ _ (groupOf (UnitaryRegular.conjugation a) (n+1))
      (UnitaryRegular.lieSpace a (n+1)) _ n ((n+1)*n) (fun _ _ => rfl)
      @hun ((classicalSection F).2 a n) mG bG μ hμ mY bY dY hY

end Langlands.Endoscopy.Generic
