import Langlands.Stabilization.Geometric.Descent.SL2Pair.ShearScale
import Langlands.Stabilization.Geometric.Descent.NeutralBlock
import Langlands.Stabilization.Geometric.Descent.BlockProjection

/-! # Constructing the ordinary Jordan basis at the quarter turn and shear -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

namespace JordanSlice.GermTransport

variable {F : Type} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary) {p : χ.Part S} {c : χ.SS S}

structure Assembly (R : J.GermTransport A D .ordinary) (w : A.Γ → ℂˣ) (p : χ.Part S) where
  regular : A.FixesRegular w
  blocks : ∀ p c, (A.rescale w).Block p c
  basis : ((R.rescale regular).onBlocks blocks).BasisOn (J.ordinaryFamily (assemble blocks) p)

theorem assembly_iff (hs : Subsingleton (LocalRationalComponents x))
    {w : A.Γ → ℂˣ} (hw : A.FixesRegular w)
    (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val) :
    Nonempty (R.Assembly w p) ↔ R.NeutralInput w p c := by
  rw [neutralInput_iff hs hw hc]
  exact ⟨fun ⟨M⟩ => ⟨M.blocks, M.basis⟩, fun ⟨L, hL⟩ => ⟨⟨hw, L, hL⟩⟩⟩

variable {R} {w : A.Γ → ℂˣ} (M : R.Assembly w p)

theorem single_iff (a : χ.OrbitalClass S) (z : ℂˣ)
    (hw : ∀ g, w g = if g = A.orbital a then z else 1) :
    let e := A.orbital a
    R.NeutralInput w e.1 (A.semisimple e) ↔
      (Submodule.span ℂ (Set.range R.ordinary) = A.blockSpace e.1 (A.semisimple e) ∧
        ∀ b, A.orbital b ≠ e → (A.orbital b).1 = e.1 → A.semisimple (A.orbital b) = A.semisimple e →
          A.invariant (A.orbital b) ∈ Set.range R.ordinary) ∧
        (z : ℂ) • A.invariant e ∈ Set.range R.ordinary := by
  dsimp only
  constructor
  · intro I
    refine ⟨⟨I.span, fun b hne hpart hcls => ?_⟩, ?_⟩
    · simpa only [hw, ite_eq_right hne, Units.val_one, one_smul] using I.orbital b hpart hcls
    · have hi := I.orbital a rfl rfl
      rw [hw, ite_eq_left rfl] at hi
      exact hi
  · rintro ⟨⟨hspan, hother⟩, hz⟩
    refine ⟨hspan, fun b hpart hcls => ?_⟩
    rw [hw]
    by_cases he : A.orbital b = A.orbital a
    · rw [he, ite_eq_left rfl]
      exact hz
    · rw [ite_eq_right he, Units.val_one, one_smul]
      exact hother b he hpart hcls

def Assembly.basisChange : DistributionBasis χ S T := assemble M.blocks

def Assembly.coordinate (hs : Subsingleton (LocalRationalComponents x)) :
    ↥(D.ΓunipAt k) ≃ ↥(J.OrdinaryLabels M.basisChange p) :=
  ((R.rescale M.regular).onBlocks M.blocks).neutralLabels hs M.basis

theorem Assembly.coordinate_form (hs : Subsingleton (LocalRationalComponents x))
    (b : ↥(D.ΓunipAt k)) :
    J.ordinaryFamily M.basisChange p (M.coordinate hs b) = R.ordinary b :=
  (((R.rescale M.regular).onBlocks M.blocks).neutralLabels_apply hs M.basis b).trans
    (((R.rescale M.regular).onBlocks_transport M.blocks _).trans (R.rescale_transport M.regular _))

theorem Assembly.orbital (a : χ.OrbitalClass S) {z : ℂˣ} (hz : w (A.orbital a) = z) :
    M.basisChange.invariant (M.basisChange.orbital a) =
      (z : ℂ) • A.invariant (A.orbital a) := by
  subst z
  exact (assemble_orbital M.blocks a).trans (A.rescale_invariant w _)

end JordanSlice.GermTransport

namespace SL2Pair

attribute [local instance] GeometricTests.partTopology

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}

local notation "p₀" => quarterTurnOrbit h hr S hj hS
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "α₀" => modelIndex hc h hr S hj hS E
local notation "l₀" => modelLabel hc h hr S hj hS E
local notation "J₀" => modelSlice hc h hr S hj
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "I₀" => RationalFibre (q₀) (D.semisimple (γ₀))
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "σ₀" => shearScale hj hS D
local notation "hs₀" => model_subsingleton_components hc h hr S

/-- The block span and the prescribed orbital forms away from the shear.
No normalization at the shear is part of this condition. -/
def ShearBlock (hS : essentialPlaces ℚ ⊆ S)
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary) : Prop :=
  let e := D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass
  Submodule.span ℂ (Set.range R.ordinary) = D.blockSpace e.1 (D.semisimple e) ∧
    ∀ a, D.orbital a ≠ e → (D.orbital a).1 = e.1 → D.semisimple (D.orbital a) = D.semisimple e →
      D.invariant (D.orbital a) ∈ Set.range R.ordinary

namespace RawQuarterTurn

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}
    {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (ho : RawQuarterTurn hS R f a)
    (hp : f.Projection (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) C
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass) (fun _ => splitLevels ℚ))
    (hu : UnipotentSeries.RawSource A (fun _ => modelLevels) a)

include ho hp hu

theorem scaled_iff (z : ℂˣ) :
    (z : ℂ) • D.invariant (γ₀) ∈ Set.range R.ordinary ↔
      ShearNormalization hj hS (D.rescale ((σ₀) z)) E := by
  rw [ho.shearScale_iff hp hu z]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨t, ht⟩ := ho.unique_shearScale hp hu |>.exists
    have he := ((ho.shearScale_iff hp hu t).mp ht).symm
    obtain ⟨_, rfl⟩ := R.unique_scaled_coordinate (hs₀) hb he
    exact he.symm
  · exact fun he => ⟨l₀, he.symm⟩

theorem basis_iff (z : ℂˣ) :
    Nonempty (R.Assembly ((σ₀) z) (γ₀).1) ↔
    ShearBlock hS R ∧ ShearNormalization hj hS (D.rescale ((σ₀) z)) E := by
  have ho' : (D.semisimple (γ₀)).val =
      (q₀).globalKernel.orbit ((q₀).globalKernel.domain S)
        ((globalGroup ℚ h hr).indices S ()) (J₀).s.val :=
    (quarterTurnLabel hc h hr S hj hS D).property
  rw [R.assembly_iff (hs₀) (shearScale_regular (D := D) (hS := hS) (hj := hj) z) ho',
    ← ho.scaled_iff hp hu z]
  exact JordanSlice.GermTransport.single_iff (R := R) (w := (σ₀) z)
    (p₀).orbitalClass z (fun _ => rfl)

theorem existsUnique_basis : ShearBlock hS R ↔
    ∃! z : ℂˣ, Nonempty (R.Assembly ((σ₀) z) (γ₀).1) := by
  constructor
  · intro hs
    obtain ⟨z, hz, he⟩ := ho.unique_shearScale hp hu
    exact ⟨z, (ho.basis_iff hp hu z).mpr ⟨hs, hz⟩, fun t ht =>
      he t ((ho.basis_iff hp hu t).mp ht).2⟩
  · rintro ⟨z, hz, _⟩
    exact ((ho.basis_iff hp hu z).mp hz).1

variable {z : ℂˣ} (M : R.Assembly (shearScale hj hS D z)
  (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass).1)

theorem assembled_label :
    M.coordinate (hs₀) (l₀) = quarterTurnLabel hc h hr S hj hS M.basisChange := by
  have hz := ((ho.basis_iff hp hu z).mp ⟨M⟩).2
  apply ((J₀).independent_ordinaryFamily M.basisChange (γ₀).1).injective
  refine (M.coordinate_form (hs₀) (l₀)).trans ?_
  have he := M.orbital (p₀).orbitalClass (z := z) (ite_eq_left rfl)
  exact (he.trans ((ho.shearScale_iff hp hu z).mp hz)).symm

theorem assembled_sums (hi : C.EllipticInputs) (g : (I₀) → ℂ) :
    let C' := (C.rescale ((σ₀) z)).onBlocks M.blocks
    let e' := M.basisChange.orbital (p₀).orbitalClass
    M.basisChange.admissibleΓ e' ∧ e' ∈ M.basisChange.Γell ∧
    f.Projection (q := q₀) C' e' (fun _ => splitLevels ℚ) ∧
    C'.aEll e' = quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEll (α₀))) ∧
    C'.aEndEll e' = quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEndEll (α₀))) := by
  intro C' e'
  have hz := ((ho.basis_iff hp hu z).mp ⟨M⟩).2
  obtain ⟨had, he, h₁, h₂⟩ := ho.normalized_sums hp hu hz g
  have hi' := (C.rescale_inputs ((σ₀) z)).mpr hi
  have hp' := (RawInvariant.rescale_projection (q := q₀) (C := C) (e := γ₀)
    (a := f) (K := fun _ => splitLevels ℚ) ((σ₀) z)).mpr hp
  have hv := (C.rescale ((σ₀) z)).onBlocks_aEll M.blocks hi' (p₀).orbitalClass
  refine ⟨had, ?_, (RawInvariant.onBlocks_projection M.blocks hi').mpr hp', hv.trans h₁, ?_⟩
  · obtain ⟨b, hb, heq⟩ := he
    exact ⟨b, hb, congrArg M.basisChange.orbital (D.orbital.injective heq)⟩
  · have hG : (globalGroup ℚ h hr).toMultipleGroup.IsQuasiSplit := ⟨(), group_quasiSplit⟩
    have hq (B : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
        (P : CoefficientFamilies.{0,v',w',r'} B) (i : B.Γ) : P.aEndEll i = P.aEll i :=
      DFunLike.congr_fun (((coefficientRecursion P).2.2.2.2.1 hG .elliptic i.1).1) i.2
    exact (hq _ C' e').trans (hv.trans
      ((hq _ (C.rescale ((σ₀) z)) (γ₀)).symm.trans h₂))

end RawQuarterTurn
end SL2Pair
end Langlands.Stabilization.Geometric.Descent
