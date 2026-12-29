import Langlands.Stabilization.Geometric.Descent.LocalOrbitalMatch
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ShearBlock

/-! # Normalizing the entire quarter-turn block by local orbital integrals -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent

open JordanSlice.GermTransport

namespace JordanSlice.GermTransport

variable {F : Type} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {R : J.GermTransport A D .ordinary} {a : χ.OrbitalClass S}

/-- Tests for the full span and measured matches away from one designated orbit. -/
structure OtherMeasures (R : J.GermTransport A D .ordinary) (a : χ.OrbitalClass S) : Prop where
  tests : J.TestSpan A D (A.orbital a).1 (A.semisimple (A.orbital a))
  local_match : ∀ b, b ≠ a → (A.orbital b).1 = (A.orbital a).1 →
    A.semisimple (A.orbital b) = A.semisimple (A.orbital a) →
    ∃ M : LocalOrbitalMatch R b, ∀ δ : χ.RegularStableClass S, b ∈ δ.orbits → M.c = M.z * M.r

theorem OtherMeasures.lines (I : R.OtherMeasures a)
    (ha : ∀ δ : χ.RegularStableClass S, a ∉ δ.orbits) {z : ℂˣ}
    (hz : (z : ℂ) • A.invariant (A.orbital a) ∈ Set.range R.ordinary) :
    R.OrbitalLines (A.orbital a).1 (A.semisimple (A.orbital a)) := by
  refine ⟨R.testSpan_iff.mp I.tests, fun b hp hc => ?_⟩
  by_cases hb : b = a
  · subst b
    exact ⟨z, fun δ h => (ha δ h).elim, hz⟩
  obtain ⟨M, hr⟩ := I.local_match b hb hp hc
  exact ⟨M.scale, fun δ h => div_eq_one.mpr (hr δ h), M.label, M.scaled.symm⟩

variable {p : χ.Part S} {c : χ.SS S} {s : A.Γ → ℂˣ}

theorem Assembly.neutral (M : R.Assembly s p) (hs : Subsingleton (LocalRationalComponents x))
    (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val) :
    R.NeutralInput s p c :=
  (R.assembly_iff hs M.regular hc).mp ⟨M⟩

theorem OrbitalLines.unique_assembly (I : R.OrbitalLines p c)
    (hs : Subsingleton (LocalRationalComponents x))
    (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val) :
    ∃! s : A.Γ → ℂˣ, SupportedAt A p c s ∧ Nonempty (R.Assembly s p) := by
  obtain ⟨s, hcov, hr, hi⟩ := I.choose
  refine ⟨s, ⟨hcov, (R.assembly_iff hs hr hc).mpr hi⟩, ?_⟩
  rintro t ⟨ht, ⟨M⟩⟩
  funext i
  by_cases he : i ∈ Set.range A.orbital ∧ i.1 = p ∧ A.semisimple i = c
  · obtain ⟨⟨b, rfl⟩, hp, hcls⟩ := he
    obtain ⟨l, hl⟩ := (M.neutral hs hc).orbital b hp hcls
    obtain ⟨m, hm⟩ := hi.orbital b hp hcls
    exact (R.unique_scaled_coordinate hs hl hm).2
  · exact (not_ne_iff.mp (mt (ht i) he)).trans (not_ne_iff.mp (mt (hcov i) he)).symm

end JordanSlice.GermTransport

namespace SL2Pair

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
local notation "hs₀" => model_subsingleton_components hc h hr S

def ShearTests (hS : essentialPlaces ℚ ⊆ S)
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary) : Prop :=
  R.OtherMeasures (quarterTurnOrbit h hr S hj hS).orbitalClass

namespace RawQuarterTurn

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}
    {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (ho : RawQuarterTurn hS R f a)
    (hp : f.Projection (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) C
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass) (fun _ => splitLevels ℚ))
    (hu : UnipotentSeries.RawSource A (fun _ => modelLevels) a)

private theorem orbit :
    (D.semisimple (γ₀)).val = (q₀).globalKernel.orbit ((q₀).globalKernel.domain S)
      ((globalGroup ℚ h hr).indices S ()) (J₀).s.val :=
  (quarterTurnLabel hc h hr S hj hS D).property

include ho hp hu

theorem normalize_block (I : ShearTests hS R) :
    ∃! s : D.Γ → ℂˣ, SupportedAt (q := q₀) D (γ₀).1 (D.semisimple (γ₀)) s ∧
      Nonempty (R.Assembly s (γ₀).1) := by
  obtain ⟨z, hz, _⟩ := ho.unique_shearScale hp hu
  have hl := OtherMeasures.lines (R := R) (a := (p₀).orbitalClass) I
    (quarterTurn_singular (hS := hS) (hj := hj))
    ((ho.scaled_iff hp hu z).mpr hz)
  exact hl.unique_assembly (hs₀) (orbit (hc := hc) (hj := hj) (hS := hS) (D := D))

variable {s : D.Γ → ℂˣ}
    (M : R.Assembly s (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass).1)

include M in
theorem normalization_at_shear :
    ShearNormalization hj hS (D.rescale (shearScale hj hS D (s (γ₀)))) E :=
  (ho.scaled_iff hp hu _).mp ((M.neutral (hs₀)
    (orbit (hc := hc) (hj := hj) (hS := hS) (D := D))).orbital (p₀).orbitalClass rfl rfl)

theorem block_coordinate :
    M.coordinate (hs₀) (l₀) = quarterTurnLabel hc h hr S hj hS M.basisChange := by
  have hz := ho.normalization_at_shear hp hu M
  apply ((J₀).independent_ordinaryFamily M.basisChange (γ₀).1).injective
  refine (M.coordinate_form (hs₀) (l₀)).trans ?_
  exact ((M.orbital (p₀).orbitalClass rfl).trans ((ho.shearScale_iff hp hu _).mp hz)).symm

theorem block_sums (hi : C.EllipticInputs) (g : (I₀) → ℂ) :
    let C' := (C.rescale s).onBlocks M.blocks
    let e' := M.basisChange.orbital (p₀).orbitalClass
    M.basisChange.admissibleΓ e' ∧ e' ∈ M.basisChange.Γell ∧ e' ∈ C'.ΓEell ∧
    f.Projection (q := q₀) C' e' (fun _ => splitLevels ℚ) ∧
    C'.aEll e' = quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEll (α₀))) ∧
    C'.aEndEll e' = quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEndEll (α₀))) := by
  intro C' e'
  have hz := ho.normalization_at_shear hp hu M
  obtain ⟨had, he, h₁, h₂⟩ := ho.normalized_sums hp hu hz g
  have he' : e' ∈ M.basisChange.Γell := by
    obtain ⟨b, hb, heq⟩ := he
    exact ⟨b, hb, congrArg M.basisChange.orbital (D.orbital.injective heq)⟩
  obtain ⟨hv, hf⟩ := (LineSlice.coefficients (q := q₀) s M.blocks C hi).2.2.2 (p₀).orbitalClass
  have heq : C'.aEll e' = (C.rescale (shearScale hj hS D (s (γ₀)))).aEll (γ₀) := by
    exact hv.trans ((congrArg (fun z : ℂˣ => (z⁻¹ : ℂˣ).val * C.aEll (γ₀))
      (show shearScale hj hS D (s (γ₀)) (γ₀) = s (γ₀) from ite_eq_left rfl).symm).trans
      (C.rescale_aEll _ _).symm)
  refine ⟨had, he', ?_, (hf _ _).mpr hp, heq.trans h₁, ?_⟩
  · exact (coefficientRecursion C').2.2.2.2.2.1 he'
  · have hG : (globalGroup ℚ h hr).toMultipleGroup.IsQuasiSplit := ⟨(), group_quasiSplit⟩
    have hq (B : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
        (P : CoefficientFamilies.{0,v',w',r'} B) (i : B.Γ) : P.aEndEll i = P.aEll i :=
      DFunLike.congr_fun (((coefficientRecursion P).2.2.2.2.1 hG .elliptic i.1).1) i.2
    exact (hq _ C' e').trans (heq.trans ((hq _ _ _).symm.trans h₂))

end RawQuarterTurn
end SL2Pair
end Langlands.Stabilization.Geometric.Descent
