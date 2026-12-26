import Langlands.Endoscopy.CoTempered.OrderedNormalization
import Langlands.Endoscopy.CoTempered.OrderedChartProof
import Langlands.Endoscopy.CoTempered.OrderedProductProof
import Langlands.Endoscopy.CoTempered.OrderedConjugationProof
import Langlands.Endoscopy.CoTempered.OrderedRationalProof
import Langlands.Endoscopy.CoTempered.PairedTrace

/-! # From the original twisted character sum to the ordered parabolic -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketTable.Transfers HarmonicAnalysis
open SimultaneousTransfer LocalGroup.OrderedOrbits BaseChange
open OrderedProduct OrderedResidual LeviIndex MeasureTheory Induction.BinaryTensor
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u t v k i g r o a l f b d z

namespace OrderedNormalization

private theorem binary (P N : LocalGroup.{g}) [SecondCountableTopology P.X]
    [SecondCountableTopology N.X] {V Z : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] (π : Representation ℂ P.X V) (ρ : Representation ℂ N.X Z)
    (hπ : IsAdmissible π) (hρ : IsAdmissible ρ) :
    Character.distribution (P.haar.prod N.haar) (external π ρ)
        (TwoFactorExternalTensor.admissible π ρ hπ hρ) =
      Distribution.tensor (Character.distribution P.haar π hπ) (Character.distribution N.haar ρ hρ) := by
  have one : TensorProduct.map (1 : Module.End ℂ V) (1 : Module.End ℂ Z) = 1 := by
    apply TensorProduct.ext'
    intro x y
    rfl
  apply LinearMap.ext
  intro h
  obtain ⟨n, a, b, hab⟩ := SchwartzBruhat.exists_tensor_expansion h
  have eq : h = ∑ j, SchwartzBruhat.tensor (a j) (b j) := by
    ext ⟨x,y⟩
    simpa using hab x y
  rw [eq, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Distribution.tensor_apply_tensor]
  have hh := PairedExtension.twisted_tensor P N π ρ hπ hρ
    (TwoFactorExternalTensor.admissible π ρ hπ hρ) 1 1 (a j) (b j)
  erw [one, twistedDistribution_one, twistedDistribution_one, twistedDistribution_one] at hh
  exact hh

private abbrev pair (P N : LocalGroup.{g}) [SecondCountableTopology P.X]
    [SecondCountableTopology N.X] : LocalGroup.{g} where
  X := P.X × N.X
  haar := P.haar.prod N.haar
  identity := ⊤

private theorem triple {H P N : LocalGroup.{g}} [SecondCountableTopology H.X]
    [SecondCountableTopology P.X] [SecondCountableTopology N.X]
    (x : H.Irr.{g,r}) (y : P.Irr.{g,r}) (z : N.Irr.{g,r}) :
    Family.character x y z = Distribution.tensor (H.theta x)
      (Distribution.tensor (P.theta y) (N.theta z)) := by
  unfold Family.character LocalGroup.theta
  rw [← binary P N]
  exact binary H (pair P N) _ _ x.property (TwoFactorExternalTensor.admissible _ _ y.property z.property)

theorem full_eq {H P N : LocalGroup.{g}} [SecondCountableTopology H.X]
    [SecondCountableTopology P.X] [SecondCountableTopology N.X]
    (A : Family.{g,r,o} H) (B : Family.{g,r,o} P) (C : Family.{g,r,o} N) :
    A.full B C = Distribution.tensor A.stable (Distribution.tensor B.stable C.stable) := by
  have left {X : LocalGroup.{g}} {Y : Type g} [TopologicalSpace Y] [T2Space Y]
      (L : Family.{g,r,o} X) (S : Distribution Y) :
      Distribution.tensor L.stable S = ∑ j, L.weight j • Distribution.tensor (X.theta (L.label j)) S := by
    change Distribution.tensorBilinear.flip S L.stable = _
    rw [Family.stable, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
  rw [left A, left B]
  unfold Family.full
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (A.weight j • ·)
  simp only [triple, ← Distribution.tensorBilinear_apply, map_sum, map_smul]
  unfold Family.stable
  simp only [map_sum, map_smul]

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

private theorem stable_eq (B : PacketTable.{t,v,k,i,g,max g r,o} K) (P : ECR.Parameter.{t,v,k,i} B.C)
    (L : B.S.PacketAt.{t,v,k,i,g,max g (max g r+1),o} P) :
    (ofPacket B P L).stable = pointStable B P L := by
  simp only [Family.stable, ofPacket, pointStable, Finset.smul_sum, mul_smul]
  rfl

set_option maxHeartbeats 3000000 in
private theorem from_identity (horb : OrderedOrbitalStatement.{g,u})
    {U : R.linear.Twists p} {w : p.Weyl} {s : A (B.P p.residual).I}
    {Y : D.OrderedCuts p.residual s} {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    {V : StableSpace F} {m : LocalMatching X V}
    (Q : R.LeviFactors p) (C : ProductChart Y m)
    (T : LeviCycles.Blocks.{t,v,k,i,g,max g r,o,d,g} U w)
    (hs : R.SignedLifts p U) (hθ : ∀ j, Function.Involutive (U.θ (p.gl j)))
    (hcy : Cycles w T.C) (hid : Identity Q C T)
    (e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p) (he : Reads (R := R) T e)
    (φ : SchwartzBruhat (R.linear.Levi p)) (h : SchwartzBruhat (T.H.X × LeviCycles.Pair D p.residual s))
    (hh : Supported D p.residual s T.H h) (hm : Matches (R := R) T Y e φ h) :
    pointTrace Q w s φ = pointTarget D p.residual s T.H T.stable h := by
  obtain ⟨a, b, c, L, hL, hn⟩ := hid
  obtain ⟨hmul, hμ, hact⟩ := (orderedConjugation w).2 Q U hs hθ T hcy e he
  obtain ⟨⟨u, v, huv⟩, hraw⟩ := orderedRational (R := R) horb T C e φ h hh
  obtain ⟨hex, hiff⟩ := hraw u v huv
  have ev := hn e he hmul hμ hact φ h hh u v huv (by
    intro δ
    obtain ⟨f, g, hfg⟩ := hex δ
    exact ⟨f, g, hfg, hiff.mp hm δ f g hfg⟩)
  rw [full_eq, stable_eq, stable_eq, ← hL] at ev
  exact ev

end OrderedNormalization

open OrderedNormalization

set_option maxHeartbeats 4200000 in
/-- Interpret the unshifted identity before changing the lift on the
residual factor. -/
theorem orderedNormalization : OrderedNormalizationStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} := by
  refine ⟨fun A B C => full_eq A B C, ?_⟩
  intro horb hmatch W _ _ K B D hend Λ S A R x p M I
  let H := A.P.F.canonicalTopologicalData
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let : CharZero A.P.F.Carrier := Algebra.charZero_of_charZero (Padic A.P.p) A.P.F.Carrier
  refine ⟨⟨M.unpaired, M.θ, M.T, M.Q, M.involution, M.lift, M.Y, ?_, ?_⟩⟩
  · intro s
    obtain ⟨hg, X, V, m, C, hsol, _⟩ := M.chart s
    exact (orderedChart horb hmatch (M.Y s) C hsol hg).1
  intro U hu w s
  have hs : R.SignedLifts p U := by
    intro w m
    unfold PacketTable.GeneralLinear.Twists.conjugate
    rw [hu.1]
    exact M.lift w m
  have hθ : ∀ j, Function.Involutive (U.θ (p.gl j)) := by
    rw [hu.1]
    exact M.involution
  obtain ⟨_, X, V, m, C, _, blocks⟩ := M.chart s
  obtain ⟨cycles, hcy⟩ := (orderedConjugation.{t,v,k,i,g,r,o,a,d} w).1
  obtain ⟨T, rfl, hid⟩ := blocks U hu w cycles hcy
  obtain ⟨⟨e, he⟩, produce⟩ := orderedProduct hend M.Q U hs hθ w s (M.Y s) T
  obtain ⟨O, _⟩ := produce e he (from_identity horb M.Q C T hs hθ hcy hid e he)
    (OrderedSwap.shift I p.residual s)
  exact ⟨O⟩

end Langlands.Endoscopy.CoTempered
