import Langlands.Endoscopy.Generic.TensorComparison
import Langlands.Endoscopy.Generic.TensorFiberProof
import Langlands.Endoscopy.Generic.TensorCoefficientProof
import Langlands.Endoscopy.Generic.GermSymmetryProof
import Langlands.Endoscopy.Generic.ClassicalComparisonProof
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof
import Langlands.Endoscopy.Tempered.OrbitalSeparationProof

/-! # Realizing the connected comparison on product charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR ClassicalPacket Filter Whittaker

universe u v w i g r o j b h z e a m p q k l d n s t

private theorem identity_symmetry {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) : A.Symmetry (.refl _) :=
  ⟨ContinuousLinearEquiv.refl F A.Y, Eventually.of_forall fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 1600000 in
theorem tensorComparison : TensorComparisonStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t} := by
  intro F _ _ _ _ _ C S P X w' s₀ D U V N _ _ _ ψ O R R' _ _ _ plus minus A B B' T
    _ _ _ _ b₁ b₂ f f' r₀ forms Δ c L ho hA hB hB' hf hf' hU hV hN hK hΔ hc htr
  obtain ⟨C₁, h₁, small, exp₁⟩ := germDilation ψ A.symm A.nondeg A.dY X.μ X.Q.characters
    A.D A.e c A.zero A.one hc A.reg A.lower A.germ
  obtain ⟨C₂, h₂, small', exp₂⟩ := germDilation ψ T.model.symm T.model.nondeg T.model.dY
    (D.pos.μ.prod D.neg.μ) (D.tensor.characters D.pos D.neg) T.model.D T.model.e c
    T.model.zero T.model.one hc T.model.reg T.model.lower T.model.germ
  have scaled : A.Scaled c C₁ := ⟨h₁, small⟩
  have scaled' : T.model.Scaled c C₂ := ⟨h₂, small'⟩
  obtain ⟨_, hc₀⟩ := tensorCoefficient.{h,h,j,j,z,z,p,q,l,d,s,t} ψ D.pos.μ D.neg.μ
    D.pos.Q.characters D.neg.Q.characters D.tensor.adm D.tensor.irr B B'
  obtain ⟨hreg, hlo, hlat, hone⟩ := hA
  have hcoeff := ordinaryCoefficient ψ A.symm A.nondeg A.dY X.μ X.Q.characters A.D A.e
    r₀ (A.x r₀) w'.U w'.χ A.zero A.one A.germ A.reg A.lower hreg hlo hlat hone
  obtain ⟨_, _, _, orbitμ, _, disjoint, nz, integral⟩ := ho
  have hi := orbitalSeparation ψ A.symm A.nondeg A.dY X.G A.x orbitμ
    A.D.regular disjoint nz integral
  let test : RegularTest.{h,h,j,j,z,z,m,max p q,k,max l d p q} X.μ (D.pos.μ.prod D.neg.μ)
      X.Q.characters (D.tensor.characters D.pos D.neg) (averagedMatching D U V N)
      w'.U w'.χ (P := R × R') (fun x => (plus x.1).U.prod (minus x.2).U)
      (fun x => prodCharacter (plus x.1).χ (minus x.2).χ) := {
    F := F, ψ := ψ, Y := A.Y, Z := T.model.Y, β := A.β, β' := T.model.β
    forms := forms, kottwitz := hK, O := O, r₀ := r₀, Δ := Δ, orbit := hΔ
    A := A.expansion c C₁, B := T.model.expansion c C₂, L := L
    source := exp₁, target := exp₂, transfer := htr C₁ C₂ scaled scaled'
    independent := hi, whittaker := hcoeff
    whittaker' := fun x => hc₀ x.1 x.2 _ _ _ _ (hB x.1) (hB' x.2) }
  obtain ⟨_, _, _, symm⟩ := tensorFiber ψ D.pos.μ D.neg.μ D.pos.Q.characters D.neg.Q.characters
    D.tensor.adm D.tensor.irr B B' T f f' hf hf'
  obtain ⟨τ, hτ⟩ := germSymmetry A _ hU
  obtain ⟨σ, hσ⟩ := germSymmetry T.model _ (symm _ _ hV (identity_symmetry B'))
  obtain ⟨ρ, hρ⟩ := germSymmetry T.model _ (symm _ _ (identity_symmetry B) hN)
  exact (classicalComparison X).2 w' D U V N (R := R × R') (fun x => plus x.1)
    (fun x => minus x.2) test (RingEquiv.refl F) continuous_id continuous_id τ σ ρ
    (hτ _ _ scaled) (hσ _ _ scaled') (hρ _ _ scaled')

end Langlands.Endoscopy.Generic
