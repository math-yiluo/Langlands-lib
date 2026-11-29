import Langlands.AbelianScheme.PolarizedFiniteLevel.ZariskiSeparation
import Langlands.AbelianScheme.PolarizedFiniteLevel.ZariskiLocality
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.SourceDefinitionProof
import Langlands.AlgebraicGeometry.OverMorphismPropertyTransport
import Langlands.GroupScheme.Descent.DisjointGroupGluing

/-! # Polarized abelian schemes over disjoint open covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open GroupScheme.Descent

/-- To check that a dual-valued map is a polarization on an open cover,
one can use the original cover maps in place of inclusions of opens. -/
theorem DualWitness.isPolarization_of_openCover (P : Prerequisites.{u})
    {S : Scheme.{u}} {A : AbelianScheme S} (𝒰 : S.OpenCover.{u})
    (W : DualWitness A) (lam : A ⟶ W.dual P)
    (hlam : ∀ i, (W.pullback P (𝒰.f i)).IsPolarization P
      (W.pullbackMap P (𝒰.f i) (W.pullback P (𝒰.f i)) lam)) :
    W.IsPolarization P lam := by
  apply DualWitness.isPolarization_of_opens (fun i => (𝒰.f i).opensRange) 𝒰.iSup_opensRange
  intro i
  let b := 𝒰.f i
  let c := b.isoOpensRange.inv
  let Wb := W.pullback P b
  let Wc := Wb.pullback P c
  have hbc : c ≫ b = b.opensRange.ι := b.isoOpensRange_inv_comp
  suffices hp : (W.pullback P (c ≫ b)).IsPolarization P
      (W.pullbackMap P (c ≫ b) (W.pullback P (c ≫ b)) lam) by
    exact (congrArg (fun d : b.opensRange.toScheme ⟶ S =>
      (W.pullback P d).IsPolarization P (W.pullbackMap P d (W.pullback P d) lam)) hbc).mp hp
  have hpol : Wc.IsPolarization P (Wb.pullbackMap P c Wc (W.pullbackMap P b Wb lam)) :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility
      _ _ c _ Wb.hasDual Wb.geometry Wb.inverseBundle Wb.evaluation
      Wc.hasDual Wc.geometry Wc.inverseBundle Wc.evaluation _ (hlam i)
  rw [W.pullbackMap_comp P b c Wb (W.pullback P (c ≫ b)) Wc lam]
  exact DualWitness.isPolarization_iso_transport P (baseChangeCompIso b c A) _ Wc _ hpol

namespace DisjointAssembly

variable {S : Scheme.{u}} (𝒰 : S.OpenCover.{u}) [IsIso (Sigma.desc 𝒰.f)]
    (A : ∀ i : 𝒰.I₀, AbelianScheme (𝒰.X i))

local notation "G" => DisjointGroupGluing.group 𝒰.f (fun i => (A i).toGrp)

private theorem isAbelian : GroupScheme.IsAbelian G := by
  have e (i : 𝒰.I₀) : (Over.pullback (𝒰.f i)).obj (G).X ≅ (A i).X :=
    (Grp.forget _).mapIso (DisjointGroupGluing.componentIso 𝒰.f (fun j => (A j).toGrp) i)
  have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  refine ⟨IsZariskiLocalAtTarget.of_openCover 𝒰 (fun i =>
    Langlands.AlgebraicGeometry.prop_hom_of_overIso @Smooth (e i) (A i).smooth),
    IsZariskiLocalAtTarget.of_openCover 𝒰 (fun i =>
      Langlands.AlgebraicGeometry.prop_hom_of_overIso @IsProper (e i) (A i).proper), ?_⟩
  rw [geometricallyConnected_iff]
  exact IsZariskiLocalAtTarget.of_openCover 𝒰 (fun i =>
    Langlands.AlgebraicGeometry.prop_hom_of_overIso (geometrically (ConnectedSpace ·)) (e i)
      ((geometricallyConnected_iff _).mp (A i).geometricallyConnected))

/-- Assemble the abelian schemes over the disjoint open cover, with the underlying
actual group given by disjoint group-scheme gluing. -/
def abelian : AbelianScheme S := by
  let hG := isAbelian 𝒰 A
  let : Smooth (G).X.hom := hG.1
  let : IsProper (G).X.hom := hG.2.1
  let : IsMonHom ι[(G).X] :=
    pointedMorphismRigidity S G G hG inferInstance inferInstance inferInstance ι[(G).X] GrpObj.one_inv
  exact ofIsAbelianOfInverseIsMonHom G hG

/-- Recover the original abelian scheme on any piece of the cover. -/
def componentIso (i : 𝒰.I₀) : (baseChange (𝒰.f i)).obj (abelian 𝒰 A) ≅ A i :=
  ofGrpIso (DisjointGroupGluing.componentIso 𝒰.f (fun j => (A j).toGrp) i)

omit A in
/-- Homomorphisms of abelian schemes are determined by restriction to the pieces. -/
theorem hom_ext {B C : AbelianScheme S} {a b : B ⟶ C}
    (h : ∀ i, (baseChange (𝒰.f i)).map a = (baseChange (𝒰.f i)).map b) : a = b := by
  have e : groupHom a = groupHom b := DisjointComponents.groupHom_ext 𝒰.f
    (fun i => congrArg (fun f => groupHom f) (h i))
  exact congrArg Additive.ofMul e

variable [QuasiSeparatedSpace S] (P : Prerequisites.{u})
    (W : ∀ i, DualWitness (A i)) (lam : ∀ i, A i ⟶ (W i).dual P)

/-- Use the Picard-zero dual of the assembled abelian scheme. -/
abbrev dualWitness : DualWitness (abelian 𝒰 A) := DualWitness.ofQuasiSeparated (abelian 𝒰 A)

local notation "B" => abelian 𝒰 A
local notation "V" => dualWitness 𝒰 A
local notation "VAt" i:max => (V).pullback P (𝒰.f i)
local notation "BC" i:max => baseChange (𝒰.f i)

private def localMap (i : 𝒰.I₀) : (BC i).obj B ⟶ (BC i).obj ((V).dual P) :=
  DualWitness.transportMap P (componentIso 𝒰 A i) (VAt i) (W i) (lam i) ≫
    ((V).baseChangeIso P (𝒰.f i) (VAt i)).inv

/-- Assemble the given actual dual-valued maps using the component and dual
comparison isomorphisms. -/
def polarizationMap : B ⟶ (V).dual P :=
  Additive.ofMul (DisjointComponents.groupHom 𝒰.f (fun i => groupHom (localMap 𝒰 A P W lam i)))

/-- The assembled map recovers each prescribed local map under dual transport. -/
theorem pullback_polarizationMap (i : 𝒰.I₀) :
    (V).pullbackMap P (𝒰.f i) (VAt i) (polarizationMap 𝒰 A P W lam) =
      DualWitness.transportMap P (componentIso 𝒰 A i) (VAt i) (W i) (lam i) := by
  have e := DisjointComponents.map_groupHom 𝒰.f (fun j => groupHom (localMap 𝒰 A P W lam j)) i
  have e' : (BC i).map (polarizationMap 𝒰 A P W lam) = localMap 𝒰 A P W lam i :=
    congrArg Additive.ofMul e
  simp only [DualWitness.pullbackMap, e', localMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A family of polarizations assembles to a polarization on the disjoint cover base. -/
theorem isPolarization_polarizationMap (h : ∀ i, (W i).IsPolarization P (lam i)) :
    (V).IsPolarization P (polarizationMap 𝒰 A P W lam) := by
  apply DualWitness.isPolarization_of_openCover P 𝒰
  intro i
  rw [pullback_polarizationMap]
  exact DualWitness.isPolarization_transportMap P (componentIso 𝒰 A i) (VAt i) (W i) (lam i) (h i)

end DisjointAssembly

end Langlands.AbelianScheme.PolarizedFiniteLevel
