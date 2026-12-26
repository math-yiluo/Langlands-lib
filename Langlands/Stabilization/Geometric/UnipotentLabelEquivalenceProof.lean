import Langlands.Stabilization.Geometric.UnipotentLabelEquivalence
import Langlands.Stabilization.Geometric.UnipotentScalarExtensionProof
import Langlands.Stabilization.Geometric.UnipotentClassProof
import Langlands.Stabilization.Geometric.JordanLocalizationProof

/-! # The rational unipotent class of an elliptic unipotent label -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

theorem GlobalKGroup.unipotentAt (G : GlobalKGroup F) (i : G.Index)
    (x : (G.component i).points) (hx : (G.component i).Unipotent x) (v : Place F) :
    ((G.localGroup v).component ((G.localization v).index i)).Unipotent
      (((G.localization v).component i).onPoints x) :=
  (((G.localization v).component i).unipotent_iff x).mpr hx

theorem GlobalKGroup.boundedOutside_of_unipotent (G : GlobalKGroup F)
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (i : G.Index) (x : (G.component i).points) (hx : (G.component i).Unipotent x) :
    G.BoundedOutside S i x := by
  rintro (w | v) hv
  · exact (hv (hS w)).elim
  · exact (unipotentBounded (F := F)).1 v _ _ (G.unipotentAt i x hx (.inr v))

private def pureOrbit (T : GeometricTests ζ S)
    (i : G.Index) (x : (G.component i).points) (hx : (G.component i).Unipotent x) :
    RationalOrbit ζ S :=
  RationalOrbit.ofUnipotent ζ T.arch i x hx (fun v => G.unipotentAt i x hx v.val)
    (G.boundedOutside_of_unipotent T.arch i x hx)

theorem Descent.RationalOrbit.factorClass_mem (a : RationalOrbit ζ S) :
    a.unipotentFactorClass ∈ G.rationalUnipotentLabels S := by
  refine ⟨a.i, a.s⁻¹ * a.x, ?_, rfl⟩
  obtain ⟨u, hu, _, he⟩ := a.jordan.2
  rwa [he, inv_mul_cancel_left]

private theorem pure_exists (D : DistributionBasis ζ S T) (e : ↥D.ΓellUnip) :
    ∃ a : RationalOrbit ζ S, a.s = 1 ∧ D.orbital a.orbitalClass = e.val := by
  obtain ⟨c, hc, he⟩ := e.property.1
  obtain ⟨i, x, hx, hm⟩ :=
    D.exists_rational_unipotent jordanLocalization hc (he.symm ▸ e.property.2)
  let a := pureOrbit T i x hx
  refine ⟨a, rfl, Eq.trans (congrArg D.orbital (Subtype.ext ?_)) he⟩
  exact Z.orbit_eq_of_point hm

theorem unipotentLabelEquivalence : UnipotentLabelEquivalenceStatement.{u} := by
  intro F _ _ G Z ζ S T D
  constructor
  · intro i x hx
    let a := pureOrbit T i x hx
    exact ⟨a, rfl, rfl, a.mem_Γunip_of_one D rfl⟩
  intro K hK
  choose p hp hl using pure_exists D
  let f : ↥D.ΓellUnip → ↥(G.rationalUnipotentLabels S) :=
    fun e => ⟨(p e).unipotentFactorClass, (p e).factorClass_mem⟩
  have cmp (e : ↥D.ΓellUnip) (a : RationalOrbit ζ S)
      (ha : D.orbital a.orbitalClass ∈ D.Γunip) :
      D.orbital (p e).orbitalClass = D.orbital a.orbitalClass ↔
        (f e).val = a.unipotentFactorClass :=
    (unipotentClass D K hK (p e) ((p e).mem_Γunip_of_one D (hp e))).2.2.2.2.2.2.1 a ha
  have inj : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    rw [← hl e, ← hl e']
    exact (cmp e (p e') ((p e').mem_Γunip_of_one D (hp e'))).mpr (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    rintro ⟨_, i, x, hx, rfl⟩
    let a := pureOrbit T i x hx
    have hu := a.mem_Γunip_of_one D rfl
    let e : ↥D.ΓellUnip :=
      ⟨D.orbital a.orbitalClass, (unipotentClass D K hK a hu).2.1, hu⟩
    refine ⟨e, Subtype.ext (((cmp e a hu).mp (hl e)).trans ?_)⟩
    change (⟨i, ConjClasses.mk (G.rationalAt S i ((1 : (G.component i).points)⁻¹ * x))⟩ :
      Σ j, ConjClasses (G.ComponentPoints S (G.indices S j))) = _
    rw [inv_one, one_mul]
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun e => ⟨⟨p e, hp e, hl e⟩, ?_⟩⟩
  intro a ha
  exact (cmp e a (ha.symm ▸ e.property.2)).mp ((hl e).trans ha.symm)

end Langlands.Stabilization.Geometric
