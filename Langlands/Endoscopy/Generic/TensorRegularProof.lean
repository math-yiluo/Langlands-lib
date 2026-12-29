import Langlands.Endoscopy.Generic.TensorRegular
import Langlands.Endoscopy.Generic.TensorFiberProof
import Langlands.Endoscopy.Generic.TensorCoefficientProof
import Langlands.Endoscopy.Generic.GermSymmetryProof
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof
import Langlands.Endoscopy.Tempered.OrbitalSeparationProof

/-! # A test before taking the three averages -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory ClassicalPacket Filter Whittaker

universe g h i j v w o p q k l d n s t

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
theorem tensorRegular : TensorRegularStatement.{g,h,i,j,v,w,o,p,q,k,l,d,n,s,t} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ _ _ H _ _ _ _ _ _ _ _ _ ν _ _ _
    K _ _ _ _ _ _ _ _ _ ρ _ _ _ I J J' _ _ _ π σ σ' adm irr M U χ O R S _ _ _ V ξ N η
    A B B' T _ _ _ _ b₁ b₂ f f' a b e r₀ forms Δ c L ho hA hB hB' hf hf' hU hV hN hK hΔ hc htr
  obtain ⟨C₁, h₁, small, exp₁⟩ := germDilation ψ A.symm A.nondeg A.dY μ π
    A.D A.e c A.zero A.one hc A.reg A.lower A.germ
  obtain ⟨C₂, h₂, small', exp₂⟩ := germDilation ψ T.model.symm T.model.nondeg T.model.dY
    (ν.prod ρ) (tensorFamily σ σ' adm irr) T.model.D T.model.e c
    T.model.zero T.model.one hc T.model.reg T.model.lower T.model.germ
  have scaled : A.Scaled c C₁ := ⟨h₁, small⟩
  have scaled' : T.model.Scaled c C₂ := ⟨h₂, small'⟩
  obtain ⟨_, hc₀⟩ := tensorCoefficient.{h,h,j,j,w,w,p,q,l,d,s,t} ψ ν ρ
    σ σ' adm irr B B'
  obtain ⟨hreg, hlo, hlat, hone⟩ := hA
  have hcoeff := ordinaryCoefficient ψ A.symm A.nondeg A.dY μ π A.D A.e
    r₀ (A.x r₀) U χ A.zero A.one A.germ A.reg A.lower hreg hlo hlat hone
  obtain ⟨_, _, _, orbitμ, _, disjoint, nz, integral⟩ := ho
  have hi := orbitalSeparation ψ A.symm A.nondeg A.dY G A.x orbitμ
    A.D.regular disjoint nz integral
  let test : RegularTest.{g,h,i,j,v,w,o,max p q,k,max l d p q} μ (ν.prod ρ) π
      (tensorFamily σ σ' adm irr) M U χ (P := R × S) (fun x => (V x.1).prod (N x.2))
      (fun x => prodCharacter (ξ x.1) (η x.2)) := {
    F := F, ψ := ψ, Y := A.Y, Z := T.model.Y, β := A.β, β' := T.model.β
    forms := forms, kottwitz := hK, O := O, r₀ := r₀, Δ := Δ, orbit := hΔ
    A := A.expansion c C₁, B := T.model.expansion c C₂, L := L
    source := exp₁, target := exp₂, transfer := htr C₁ C₂ scaled scaled'
    independent := hi, whittaker := hcoeff
    whittaker' := fun x => hc₀ x.1 x.2 _ _ _ _ (hB x.1) (hB' x.2) }
  obtain ⟨_, _, _, symm⟩ := tensorFiber ψ ν ρ σ σ'
    adm irr B B' T f f' hf hf'
  obtain ⟨τ, hτ⟩ := germSymmetry A _ hU
  obtain ⟨σ₁, hσ⟩ := germSymmetry T.model _ (symm _ _ hV (identity_symmetry B'))
  obtain ⟨σ₂, hρ⟩ := germSymmetry T.model _ (symm _ _ (identity_symmetry B) hN)
  exact ⟨test, τ, σ₁, σ₂, hτ _ _ scaled, hσ _ _ scaled', hρ _ _ scaled'⟩

end Langlands.Endoscopy.Generic
