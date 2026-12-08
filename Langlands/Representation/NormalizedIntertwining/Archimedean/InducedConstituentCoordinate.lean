import Langlands.Representation.Archimedean.GKStableQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockInductionSubquotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction

/-! # Constituents under a change of inducing coefficient -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear
open BlockInductionSubquotient ConstituentCompression
open HarishChandraPair (coefficientIntertwiners mem_coefficientIntertwiners)
open Langlands.Automorphic.PlaceComponent (restrictCompact restrictLie)
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {J : Type*} [AddCommGroup J] [Module ℂ J]
  {σ : Representation ℂ (Matrix.unitaryGroup (Fin N) F) J}
  {τ : (ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) →ₗ⁅ℂ⁆ Module.End ℂ J}
  {A : Blocks F B} {s : Fin B.length → ℂ} {j : Fin B.length}

private theorem inducedCoordinate_mono :
    Monotone (inducedCoordinate A s j) := by
  intro W U h f hf
  refine mem_inducedCoordinate.mpr fun k => LeviTensor.leviSpan_mono ?_ (mem_inducedCoordinate.mp hf k)
  intro i
  by_cases hi : i = j
  · subst i
    simp only [coordinateSpaces, Function.update_self]
    exact Submodule.map_mono h
  · simp [coordinateSpaces, Function.update_of_ne hi]

private theorem inducedCoordinate_bot :
    inducedCoordinate A s j ⊥ = ⊥ := by
  have hspan : LeviTensor.leviSpan (coordinateSpaces A j ⊥) = ⊥ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨v, rfl⟩
    have hv : (v j).val = (0 : Langlands.GeneralLinear (B.size j) F → ℂ) := by
      simpa only [coordinateSpaces, Function.update_self, Submodule.map_bot, Submodule.mem_bot]
        using (v j).prop
    change _ ∈ (⊥ : Submodule ℂ (B.Levi F → ℂ))
    apply (Submodule.mem_bot (R := ℂ)).mpr
    funext m
    exact Finset.prod_eq_zero (Finset.mem_univ j) (congrFun hv (m j))
  refine le_antisymm ?_ bot_le
  intro f hf
  apply (Submodule.mem_bot (R := ℂ)).mpr
  apply compactRestriction_injective s
  funext k
  have hk := mem_inducedCoordinate.mp hf k
  rw [hspan, Submodule.mem_bot] at hk
  rw [map_zero, Pi.zero_apply]
  change slice B s f.val k.val = 0
  exact hk

/-- Every constituent of the induction after replacing one coefficient by its
quotient is a constituent of the original induction. -/
theorem inducedGKConstituent_of_coefficientSurjection (hkernel : BlockInductionKernelFor F)
    {d b : Block F (B.size j)} (hd : A j = d)
    (a : coefficientIntertwiners d.gkRep d.gkLie b.gkRep b.gkLie)
    (ha : Function.Surjective a.val)
    (h : IsGKConstituent (inducedRep (Function.update A j b) s)
      (inducedLie (Function.update A j b) s) σ τ) :
    IsGKConstituent (inducedRep A s) (inducedLie A s) σ τ := by
  subst d
  obtain ⟨Φ, hΦ, _, _⟩ := (hkernel N B A s j).2 b a.val a.prop ha
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp Φ.prop
  exact h.of_surjective Φ.val hΦ hK hL

set_option maxHeartbeats 800000 in
/-- A simple constituent of the induction survives replacement of one coefficient
by its quotient, or it occurs in the induction from a simple subquotient of the
coefficient kernel. In the latter case each standard module surjecting onto that
subquotient gives an induction containing the constituent. -/
theorem inducedGKConstituent_update_or_cover
    (hkernel : BlockInductionKernelFor F) (hquotient : BlockInductionQuotientFor F)
    {b : Block F (B.size j)}
    (a : coefficientIntertwiners (A j).gkRep (A j).gkLie b.gkRep b.gkLie)
    (ha : Function.Surjective a.val)
    (h₁ : WellFoundedLT (GKStableSubspaces (A j).gkRep (A j).gkLie))
    (h₂ : WellFoundedGT (GKStableSubspaces (A j).gkRep (A j).gkLie))
    (hJ : IsIrreducibleGKModule σ τ)
    (h : IsGKConstituent (inducedRep A s) (inducedLie A s) σ τ) :
    IsGKConstituent (inducedRep (Function.update A j b) s) (inducedLie (Function.update A j b) s) σ τ ∨
      ∃ U W : GKStableSubspaces (A j).gkRep (A j).gkLie,
        W.val ≤ LinearMap.ker a.val ∧ U ⋖ W ∧
        ∀ (c : Block F (B.size j))
          (p : coefficientIntertwiners c.gkRep c.gkLie
            (subquotientRep (A j).gkRep W.prop.1 U.prop.1)
            (subquotientLie (A j).gkLie W.prop.2 U.prop.2)),
          Function.Surjective p.val →
            IsGKConstituent (inducedRep (Function.update A j c) s)
              (inducedLie (Function.update A j c) s) σ τ := by
  obtain ⟨hstable, hind⟩ := hkernel N B A s j
  obtain ⟨Φ, _, hΦker, _⟩ := hind b a.val a.prop ha
  obtain ⟨haK, haL⟩ := mem_coefficientIntertwiners.mp a.prop
  obtain ⟨hΦK, hΦL⟩ := mem_coefficientIntertwiners.mp Φ.prop
  let C : GKStableSubspaces (A j).gkRep (A j).gkLie :=
    ⟨LinearMap.ker a.val,
      ⟨fun k x hx => by rw [LinearMap.mem_ker, haK, LinearMap.mem_ker.mp hx, map_zero],
        fun X x hx => by rw [LinearMap.mem_ker, haL, LinearMap.mem_ker.mp hx, map_zero]⟩⟩
  let I : GKStableSubspaces (A j).gkRep (A j).gkLie
      →o GKStableSubspaces (inducedRep A s) (inducedLie A s) :=
    ⟨fun V => ⟨inducedCoordinate A s j V.val, hstable V.val V.prop⟩,
      fun _ _ hle => inducedCoordinate_mono hle⟩
  have hI : I ⊥ = ⊥ := Subtype.ext inducedCoordinate_bot
  let ops := Sum.elim (fun k => inducedRep A s k) (inducedLie A s)
  have hK : ∀ i x, x ∈ (I C).val → ops i x ∈ (I C).val := by
    rintro (k | X)
    · exact (I C).prop.1 k
    · exact (I C).prop.2 X
  have hΦops : ∀ i x,
      Φ.val (ops i x) =
        Sum.elim (fun k => inducedRep (Function.update A j b) s k)
          (inducedLie (Function.update A j b) s) i (Φ.val x) := by
    rintro (k | X)
    · exact hΦK k
    · exact hΦL X
  rcases IsOperatorConstituent.ker_or_target h Φ.val hΦops hΦker hK
      (fun V hV => hJ.2 V (fun k => hV (.inl k)) (fun X => hV (.inr X))) with hC | hNew
  · right
    have hrestr : (fun i => (ops i).restrict (hK i)) =
        Sum.elim (fun k => restrictCompact (I C).prop k) (restrictLie (I C).prop) := by
      funext i
      cases i <;> rfl
    rw [hrestr] at hC
    obtain ⟨U, W, hWC, hUW, hQ⟩ := exists_covBy_of_stableSubspace_constituent h₁ h₂ I hI hJ hC
    refine ⟨U, W, hWC, hUW, fun c p hp => ?_⟩
    obtain ⟨Ψ, hΨ, hΨsurj, _, _⟩ :=
      hquotient N B A s j W.val U.val W.prop U.prop hUW.le c p.val p.prop hp (I W).prop (I U).prop
    obtain ⟨hΨK, hΨL⟩ := mem_coefficientIntertwiners.mp hΨ
    exact IsGKConstituent.of_surjective
      (ρ' := subquotientRep (inducedRep A s) (I W).prop.1 (I U).prop.1)
      (π' := subquotientLie (inducedLie A s) (I W).prop.2 (I U).prop.2) hQ Ψ hΨsurj hΨK hΨL
  · exact Or.inl hNew

end Langlands.NormalizedIntertwining.Archimedean
