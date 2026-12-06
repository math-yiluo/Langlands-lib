import Langlands.Shimura.PEL.HarrisKottwitzDualCentreAbsoluteLocalization
import Langlands.GaloisCohomology.Global.Localization
import Langlands.GaloisCohomology.CompactSupport.TateModified.OrderTwo

/-! # The Hasse kernel of a quadratic dual centre -/

noncomputable section

open CategoryTheory NumberField IsDedekindDomain
open Langlands.Galois Langlands.GaloisCohomology Langlands.ProfiniteCohomology
open scoped Matrix

set_option autoImplicit false

universe u v

namespace Langlands.Shimura.KottwitzGlobal

section Representation

variable {Γ : Type u} [Group Γ] {B : Type v} [CommGroup B]

/-- View an abelian multiplicative centre as an integral Galois module, with
inversion on the nontrivial coset of the quadratic character. -/
def quadraticCentreRep (ε : Γ →* Multiplicative (ZMod 2)) : Rep.{v} ℤ Γ :=
  Rep.of (X := Additive B)
    { toFun := fun s => if ε s = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro s t
        by_cases hs : ε s = 1
        · simp [map_mul, hs]
        by_cases ht : ε t = 1
        · simp [map_mul, ht, hs]
        have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
          change Nat.card (ZMod 2) = 2
          rw [Nat.card_eq_fintype_card, ZMod.card]
        obtain ⟨q, _, hq⟩ := (Nat.card_eq_two_iff' (1 : Multiplicative (ZMod 2))).mp hcard
        have hsq : ε s ^ Nat.card (Multiplicative (ZMod 2)) = 1 := pow_card_eq_one'
        have hst : ε (s * t) = 1 := by
          rw [map_mul, (hq _ ht).trans (hq _ hs).symm]
          simpa only [hcard, pow_two] using hsq
        simp [hst, hs, ht] }

theorem quadraticCentreRep_apply (ε : Γ →* Multiplicative (ZMod 2)) (s : Γ) (z : B) :
    (quadraticCentreRep (B := B) ε).ρ s (Additive.ofMul z) =
      Additive.ofMul (quadraticAction ε s z) := by
  change (if ε s = 1 then (1 : Module.End ℤ (Additive B)) else -1) (Additive.ofMul z) = _
  by_cases hs : ε s = 1 <;> simp [hs, quadraticAction]

theorem isSmoothRep_quadraticCentreRep [TopologicalSpace Γ]
    (ε : Γ →* Multiplicative (ZMod 2)) (hε : IsLocallyConstant ε) :
    IsSmoothRep (quadraticCentreRep (B := B) ε) := by
  have hker : IsOpen (ε.ker : Set Γ) := hε.isOpen_fiber 1
  refine ⟨fun z => ⟨⟨ε.ker, hker⟩, fun s => ?_⟩⟩
  have hs : ε s.val = 1 := s.property
  change (quadraticCentreRep (B := B) ε).ρ s.val (Additive.ofMul (Additive.toMul z)) = z
  exact (quadraticCentreRep_apply (B := B) ε s.val (Additive.toMul z)).trans (by
    simp only [quadraticAction, ite_eq_left hs]
    rfl)

end Representation

private theorem cohomologyπ_one_eq_zero_iff_coboundary
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {A : Rep.{0} ℤ Γ} [IsSmoothRep A] (c : cocycles A 1) :
    cohomologyπ A 1 c = 0 ↔
      ∃ b : A, ∀ s, cochainOf A (cocycleι A 1 c) ![s] = A.ρ s b - b := by
  change ((cochains A).homologyπ 1).hom c = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨cochainOf A w Fin.elim0, fun s => ?_⟩
    have he := congrArg (fun x => cochainOf A x ![s]) hw
    rw [OrderTwo.cochainOf_d_zero] at he
    exact he.symm
  · rintro ⟨b, hb⟩
    refine ⟨mkCochain A (fun _ => b) (IsLocallyConstant.const b), ?_⟩
    apply cochainOf_injective
    funext w
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw, OrderTwo.cochainOf_d_zero]
    exact (hb (w 0)).symm

section NumberField

variable {K B : Type} [Field K] [NumberField K] [CommGroup B]

local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

/-- The first cohomology of the sign-action centre has trivial Hasse kernel.
In fact, vanishing of the restrictions at the finite places suffices. -/
theorem eq_zero_of_finiteLocalization_eq_zero_quadraticCentreRep
    (ε : Γ →* Multiplicative (ZMod 2)) (hε : IsLocallyConstant ε) :
    letI := isSmoothRep_quadraticCentreRep (B := B) ε hε
    let A := quadraticCentreRep (B := B) ε
    ∀ x : cohomology A 1,
      (∀ v : HeightOneSpectrum (𝓞 K), (localCohomologyMap (v.adicCompletion K)
        ((PlaceEmbeddings.standard K).finite v) A 1).hom x = 0) →
      x = 0 := by
  intro A x hx
  let : IsSmoothRep A := isSmoothRep_quadraticCentreRep (B := B) ε hε
  obtain ⟨c, rfl⟩ := cohomologyπ_surjective A 1 x
  let a (s : Γ) : B := Additive.toMul (cochainOf A (cocycleι A 1 c) ![s])
  have ha : IsLocallyConstant a := by
    have hcont : Continuous fun s : Γ => (![s] : Fin 1 → Γ) := by
      apply continuous_pi
      intro i
      fin_cases i
      exact continuous_id
    exact ((isLocallyConstant_cochainOf (cocycleι A 1 c)).comp_continuous hcont).comp Additive.toMul
  have hc : ∀ s t, a (s * t) = a s * quadraticAction ε s (a t) := by
    intro s t
    let c₁ (y : Γ) : A := cochainOf A (cocycleι A 1 c) ![y]
    have hd : A.ρ s (c₁ t) - c₁ (s * t) + c₁ s = 0 := OrderTwo.cocycle_one A c s t
    have hadd : c₁ (s * t) = c₁ s + A.ρ s (c₁ t) := by
      calc
        _ = c₁ s + A.ρ s (c₁ t) - (A.ρ s (c₁ t) - c₁ (s * t) + c₁ s) := by abel
        _ = _ := by rw [hd, sub_zero]
    change Additive.ofMul (a (s * t)) =
      Additive.ofMul (a s) + Additive.ofMul (quadraticAction ε s (a t))
    rw [← quadraticCentreRep_apply]
    exact hadd
  have hlocal (v : HeightOneSpectrum (𝓞 K))
      (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) :
      ∃ b : B, ∀ s : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
            AlgebraicClosure (v.adicCompletion K),
        let g := decompositionHom (v.adicCompletion K) ι s
        a g = b⁻¹ * quadraticAction ε g b := by
    let Kv := v.adicCompletion K
    let φ := decompositionHom Kv ι
    let D := Rep.res φ.toMonoidHom A
    let : IsSmoothRep D := by
      dsimp [D]
      infer_instance
    have hxι : (localCohomologyMap Kv ι A 1).hom (cohomologyπ A 1 c) = 0 := by
      obtain ⟨s, rfl⟩ := exists_eq_comp_of_normal ((PlaceEmbeddings.standard K).finite v) ι
      rw [localCohomologyMap_comp, ModuleCat.comp_apply, hx v, map_zero]
    have hz : cohomologyπ D 1 (cocyclesMap φ (𝟙 D) 1 c) = 0 :=
      (map_cohomologyπ φ (𝟙 D) c).symm.trans hxι
    obtain ⟨b, hb⟩ := (cohomologyπ_one_eq_zero_iff_coboundary _).mp hz
    let b₀ : B := Additive.toMul b
    refine ⟨b₀, fun s => ?_⟩
    have he := hb s
    rw [cochainOf_cocycleι_cocyclesMap] at he
    change cochainOf A (cocycleι A 1 c) (φ ∘ ![s]) = A.ρ (φ s) b - b at he
    have htuple : φ ∘ ![s] = ![φ s] := by
      funext i
      fin_cases i
      rfl
    have hact : A.ρ (φ s) b = Additive.ofMul (α := B) (quadraticAction ε (φ s) b₀) :=
      quadraticCentreRep_apply (B := B) ε (φ s) b₀
    rw [htuple, hact] at he
    change a (φ s) = quadraticAction ε (φ s) b₀ / b₀ at he
    rw [div_eq_mul_inv, mul_comm] at he
    exact he
  obtain ⟨b, hb⟩ := exists_global_coboundary_of_local_quadraticAction ε a hε ha hc hlocal
  apply (cohomologyπ_one_eq_zero_iff_coboundary c).mpr
  refine ⟨Additive.ofMul (α := B) b, fun s => ?_⟩
  have hact : A.ρ s (Additive.ofMul b) = Additive.ofMul (α := B) (quadraticAction ε s b) :=
    quadraticCentreRep_apply (B := B) ε s b
  have hdiv : a s = quadraticAction ε s b / b := by
    rw [div_eq_mul_inv, mul_comm]
    exact hb s
  exact (congrArg (Additive.ofMul (α := B)) hdiv).trans
    (congrArg (fun y : A => y - (show A from Additive.ofMul (α := B) b)) hact.symm)

/-- The quadratic-centre coefficient representation has zero absolute Hasse kernel in degree one. -/
theorem absoluteSha_quadraticCentreRep_eq_bot
    (ε : Γ →* Multiplicative (ZMod 2)) (hε : IsLocallyConstant ε) :
    letI := isSmoothRep_quadraticCentreRep (B := B) ε hε
    absoluteSha (PlaceEmbeddings.standard K) (quadraticCentreRep (B := B) ε) 1 = ⊥ := by
  let := isSmoothRep_quadraticCentreRep (B := B) ε hε
  apply le_antisymm ?_ bot_le
  intro x hx
  exact AddSubgroup.mem_bot.mpr
    (eq_zero_of_finiteLocalization_eq_zero_quadraticCentreRep (B := B) ε hε x
      ((mem_absoluteSha _ _).mp hx).1)

end NumberField

end Langlands.Shimura.KottwitzGlobal
