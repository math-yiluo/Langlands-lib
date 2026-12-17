import Langlands.GroupScheme.SmoothConnectedSubalgebraDescent
import Langlands.GroupScheme.SmoothConnectedSeparatedProof
import Langlands.GroupScheme.SmoothFieldComponent
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof
import Langlands.GroupScheme.RelativeIdentityComponent.GeometricallyConnected
import Langlands.GroupScheme.RelativeIdentityComponentProperties
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.AbelianScheme.SubalgebraDescentProof

/-! # Approximation by smooth commutative groups with connected geometric fibres -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.NoetherianApproximation
open Langlands.AbelianScheme.SubalgebraDescentProof
open Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.GroupScheme

/-- Quasi-compactness follows from the groups over the residue fields. -/
theorem quasiCompact_of_smooth_geometricallyConnected {S : Scheme.{u}}
    [QuasiSeparatedSpace S] (G : GroupScheme S) [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] : QuasiCompact G.X.hom := by
  have hs (s : S) : Smooth (residueFiber G s).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom (S.fromSpecResidueField s)))
  refine quasiCompact_of_residueFibers G hs (fun _ => inferInstance) fun s => ?_
  have := hs s
  have : ConnectedSpace (residueFiber G s).X.left :=
    inferInstanceAs (ConnectedSpace (G.X.hom.fiber s))
  have := quasiCompact_of_smooth_connected (residueFiber G s)
  exact QuasiCompact.compactSpace_of_compactSpace (residueFiber G s).X.hom

end Langlands.GroupScheme

namespace Langlands.CommGroupScheme

/-- The identity component of a smooth model is still a model if the original
geometric fibres are connected. -/
private theorem connectedModel {S T : Scheme.{u}} (b : S ⟶ T) (G : CommGroupScheme S)
    (hc : GeometricallyConnected G.X.hom) (K : GroupScheme T) [IsCommMonObj K.X]
    (hs : Smooth K.X.hom) (e : G.toGrp ≅ (GroupScheme.baseChange b).obj K) :
    ∃ H : CommGroupScheme T, Smooth H.X.hom ∧ GeometricallyConnected H.X.hom ∧
      Nonempty (G.toGrp ≅ (GroupScheme.baseChange b).obj H.toGrp) := by
  obtain ⟨J, i, hi, hjs, hjc⟩ := smoothStructure.1 T K hs
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have := GroupScheme.isCommMonObj_of_mono i
  have hbase := smoothStructure.2.2 T K hs J i hi S b
  have : GeometricallyConnected ((GroupScheme.baseChange b).obj K).X.hom :=
    prop_of_iso @GeometricallyConnected e hc
  have hid := GroupScheme.isRelativeIdentityComponent_id_of_geometricallyConnected
    ((GroupScheme.baseChange b).obj K)
  exact ⟨{toGrp := J}, hjs, hjc, ⟨e ≪≫ hid.iso hbase⟩⟩

/-- Approximation of smooth commutative groups with geometrically connected fibres. -/
theorem smoothConnectedSubalgebraDescent : SmoothConnectedSubalgebraDescentStatement.{u} := by
  intro A G hs hc
  have := GroupScheme.smoothConnectedSeparated G.toGrp hs hc
  have := GroupScheme.quasiCompact_of_smooth_geometricallyConnected G.toGrp
  obtain ⟨T₀, hT₀, -, X₀, f₀, π, hlfp, hqc, hqs, hπ⟩ :=
    schemeSubalgebraDescent (A₀ := ↥(⊥ : Subalgebra ℤ A)) (A := A) G.X.hom (∅ : Finset A)
  obtain ⟨T₁, hT₁, -, H, a, ha, hcomm, ⟨e⟩⟩ :=
    GroupScheme.subalgebraDescent (A₀ := ↥T₀) (A := A) f₀ G.toGrp π hπ (∅ : Finset A)
  let R := T₁.restrictScalars ℤ
  have hR : R.FG := fg_restrictScalars_bot T₀ T₁ hT₀ hT₁
  have : IsCommMonObj H.X := hcomm inferInstance
  have : QuasiCompact H.X.hom := MorphismProperty.of_isPullback (P := @QuasiCompact) ha hqc
  have : LocallyOfFinitePresentation H.X.hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) ha hlfp
  have : Smooth (pullback.snd H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap ↥R A)))) :=
    prop_of_iso @Smooth e hs
  obtain ⟨T₂, hT₂, -, hsm⟩ := smoothSubalgebraDescent (A₀ := ↥R) (A := A) H.X.hom (∅ : Finset A)
  let c := Spec.map (CommRingCat.ofHom (algebraMap ↥R ↥T₂))
  let b := Spec.map (CommRingCat.ofHom (algebraMap ↥T₂ A))
  let K := (GroupScheme.baseChange c).obj H
  have : IsCommMonObj K.X := Functor.isCommMonObj_obj (F := Over.pullback c) (M := H.X)
  refine ⟨T₂.restrictScalars ℤ, fg_restrictScalars R T₂ hR hT₂, connectedModel b G hc K hsm ?_⟩
  exact e ≪≫ eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj H)
    (specMap_comp R T₂)) ≪≫ GroupScheme.baseChangeCompIso c b H

end Langlands.CommGroupScheme
