import Langlands.Stabilization.Global.HeckeRegroup
import Langlands.Stabilization.Spectral.AdelicTestTypes

/-! # Spherical decomposition on tests invariant under the outside compact -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral
universe v w

namespace HeckeBiInvariant

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
  {K : AdelicLevels F G} {V : Finset (FinitePlace F)}

local notation "A" => AdelicGroupPoints F G
local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- Only left invariance is needed to detect a fixed vector. -/
def LeftFixed (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (f : D.Test) : Prop :=
  ∀ k ∈ CanonicalSelectedTrace.outside (G := G) K.L V, ∀ x : A, f.val (k * x) = f.val x

variable (π : AdelicOmegaRep.{0,v} D)

theorem fixed_integrated [IsAffineHom G.X.hom] (f : D.Test) (hf : LeftFixed K V f)
    (x : π.V) (k : A) (hk : k ∈ CanonicalSelectedTrace.outside (G := G) K.L V) :
    π.rho k (π.integrated f x) = π.integrated f x := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  have h := (π.integrals f).choose_spec.2 x
  change (l.comp (π.rho k)) ((π.integrals f).choose x) = l ((π.integrals f).choose x)
  rw [h, h, ← integral_mul_left_eq_self (fun y => f.val y * l (π.rho y x)) k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simp only [hf k hk, map_mul]; rfl)

theorem unramified [IsAffineHom G.X.hom] (f : D.Test) (hf : LeftFixed K V f)
    (hne : π.character f ≠ 0) : π.UnramifiedOff K V := by
  by_contra hn
  have hz (x : π.V) : π.integrated f x = 0 := by
    by_contra hx
    exact hn ⟨_, hx, fixed_integrated π f hf x⟩
  have hop : π.twistedOperator f = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hz (π.twist x.val)
  exact hne (by rw [AdelicOmegaRep.character, hop, map_zero])

theorem unique_label {c c' : K.Character V} (h : π.HasSphericalLabel K V c)
    (h' : π.HasSphericalLabel K V c') : c = c' := by
  obtain ⟨x, hx, fixed⟩ := h.1
  let y : fixedVectors (π.ordinary.comp (awayPoints F G V).subtype) (K.away V).subgroup :=
    ⟨x, by
      intro k
      exact fixed k.val.val (by rw [← K.away_eq V]; exact ⟨k.val, k.property, rfl⟩)⟩
  have hy : y ≠ 0 := fun he => hx (congrArg Subtype.val he)
  apply AlgHom.ext
  intro a
  exact smul_left_injective ℂ hy ((h.2 y Submodule.mem_top a).symm.trans
    (h'.2 y Submodule.mem_top a))

variable {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)
  (d : I → ℂ)

theorem trace_part (V : Finset (FinitePlace F)) (ν : InfChar) (c : K.Character V) (f : D.Test) :
    S.trace (S.part d V ν c) f = ∑' i, S.part d V ν c i * (S.rep i).character f := by
  unfold AdelicSpectrum.trace
  rw [tsum_eq_single ν]
  · apply tsum_congr
    intro i
    by_cases hi : S.infinitesimal i = ν
    · simp [AdelicSpectrum.infinitesimalPart, hi]
    · simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hi, Set.indicator]
  · intro ν' hm
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro i
    by_cases hi : S.infinitesimal i = ν
    · simp [AdelicSpectrum.infinitesimalPart, hi, Ne.symm hm]
    · simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hi, Set.indicator]

theorem finite_traceAt (ht : AdelicTestTypesStatement) (hd : S.FiniteAtTypes d)
    (ν : InfChar) (f : D.Test) :
    (Function.support fun i => S.infinitesimalPart d ν i * (S.rep i).character f).Finite := by
  obtain ⟨T, hT⟩ := (ht D K).2.1 f
  apply (hd ν T).subset
  intro i hi
  have h := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
  have hm := Set.indicator_apply_ne_zero.mp h.1
  exact ⟨hm.2, hm.1, f, hT, h.2⟩

theorem finite_part (ht : AdelicTestTypesStatement) (hd : S.FiniteAtTypes d)
    (V : Finset (FinitePlace F)) (ν : InfChar) (c : K.Character V) (f : D.Test) :
    (Function.support fun i => S.part d V ν c i * (S.rep i).character f).Finite := by
  apply (finite_traceAt S d ht hd ν f).subset
  intro i hi
  have h := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
  exact mul_ne_zero (Set.indicator_apply_ne_zero.mp h.1).2 h.2

theorem single_character [IsAffineHom G.X.hom] (hV : ram ⊆ V)
    (ν : InfChar) (f : D.Test) (hf : LeftFixed K V f) (i : I) :
    HasSum (fun c => S.part d V ν c i * (S.rep i).character f)
      (S.infinitesimalPart d ν i * (S.rep i).character f) := by
  by_cases hi : (S.rep i).character f = 0
  · simp [hi, hasSum_zero]
  obtain ⟨c, hc⟩ := S.spherical i V hV (unramified _ f hf hi)
  refine (hasSum_ite_eq c _).congr_fun fun e => ?_
  by_cases he : e = c
  · subst e
    simp [AdelicSpectrum.part, hc]
  have he' : ¬ (S.rep i).HasSphericalLabel K V e := fun h => he (unique_label _ h hc)
  simp [AdelicSpectrum.part, he, he']

theorem sum_parts [IsAffineHom G.X.hom] (ht : AdelicTestTypesStatement)
    (hd : S.FiniteAtTypes d) (hV : ram ⊆ V) (ν : InfChar) (f : D.Test)
    (hf : LeftFixed K V f) :
    HasSum (fun c => S.trace (S.part d V ν c) f) (S.traceAt d ν f) := by
  let s := (finite_traceAt S d ht hd ν f).toFinset
  have hz (i : I) (hi : i ∉ s) : S.infinitesimalPart d ν i * (S.rep i).character f = 0 := by
    simpa only [s, Set.Finite.mem_toFinset, Function.mem_support, not_ne_iff] using hi
  rw [AdelicSpectrum.traceAt, tsum_eq_sum hz]
  refine (hasSum_sum (s := s) (fun i _ => single_character S d hV ν f hf i)).congr_fun ?_
  intro c
  rw [trace_part]
  apply tsum_eq_sum
  intro i hi
  by_cases h : (S.rep i).HasSphericalLabel K V c
  · simpa [AdelicSpectrum.part, h] using hz i hi
  · simp [AdelicSpectrum.part, h]

section Linearity

private theorem integrable_entry (f : D.Test) (x : π.V) (l : π.V →L[ℂ] ℂ) :
    Integrable (fun y : A => f.val y * l (π.rho y x)) Measure.haar := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact f.property.1.1.1.mul
      (l.continuous.comp (π.continuous_action.comp (continuous_id.prodMk continuous_const)))
  · exact f.property.1.2.1.mul_right

theorem character_add (f g h : D.Test) (he : h.val = f.val + g.val) :
    π.character h = π.character f + π.character g := by
  have hop (x : π.V) : π.integrated h x = π.integrated f x + π.integrated g x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    unfold AdelicOmegaRep.integrated
    rw [map_add, (π.integrals h).choose_spec.2, (π.integrals f).choose_spec.2,
      (π.integrals g).choose_spec.2, ← integral_add (integrable_entry π f x l)
        (integrable_entry π g x l)]
    simp only [he, Pi.add_apply, add_mul]
  have ht : π.twistedOperator h = π.twistedOperator f + π.twistedOperator g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hop (π.twist x.val)
  rw [AdelicOmegaRep.character, ht, map_add]
  rfl

theorem character_smul (f h : D.Test) (a : ℂ) (he : h.val = a • f.val) :
    π.character h = a • π.character f := by
  have hop (x : π.V) : π.integrated h x = a • π.integrated f x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    unfold AdelicOmegaRep.integrated
    rw [map_smul, (π.integrals h).choose_spec.2, (π.integrals f).choose_spec.2]
    simp only [he, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have ht : π.twistedOperator h = a • π.twistedOperator f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hop (π.twist x.val)
  rw [AdelicOmegaRep.character, ht, map_smul]
  rfl

variable {W : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
  (e : W → D.Test) (he : ∀ f, (e f).val = f.val)

include he in
theorem linear_character_sum (b : I → ℂ)
    (hs : ∀ f : D.Test, (Function.support fun i => b i * (S.rep i).character f).Finite) :
    ∃ L : W →ₗ[ℂ] ℂ, ∀ f, L f = ∑' i, b i * (S.rep i).character (e f) := by
  have summable (f : W) : Summable (fun i => b i * (S.rep i).character (e f)) :=
    summable_of_hasFiniteSupport (hs (e f))
  refine ⟨{ toFun := fun f => ∑' i, b i * (S.rep i).character (e f)
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro f g
    rw [← (summable f).tsum_add (summable g)]
    apply tsum_congr
    intro i
    rw [character_add _ (e f) (e g) (e (f + g)) (by rw [he, he, he]; rfl), mul_add]
  · intro a f
    simp only [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [character_smul _ (e f) (e (a • f)) a (by rw [he, he]; rfl),
      smul_eq_mul, mul_left_comm]

theorem linear_series {J E : Type*} [AddCommMonoid E] [Module ℂ E] (L : J → E →ₗ[ℂ] ℂ)
    (hs : ∀ f, Summable (fun j => L j f)) :
    ∃ H : E →ₗ[ℂ] ℂ, ∀ f, H f = ∑' j, L j f := by
  refine ⟨{ toFun := fun f => ∑' j, L j f
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro f g
    simp only [map_add, (hs f).tsum_add (hs g)]
  · intro a f
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, tsum_mul_left]

end Linearity

end HeckeBiInvariant

open HeckeRegroup HeckeBiInvariant

/-- Form the linear distributions before imposing a support condition on
the outside factor. Pair summability permits an unordered sum on the shell. -/
def HeckeBiInvariantStatement : Prop :=
  AdelicTestTypesStatement → AdelicUnitSumStatement.{v,w} → AdelicLevelSumStatement.{v,w,0} →
  HeckeRegroupStatement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)
    (d : I → ℂ), S.IsSemiFinite N d →
    ∀ (W : Submodule ℂ (AdelicGroupPoints F G → ℂ)) (e : W → D.Test),
    (∀ f, (e f).val = f.val) →
    ∃ (L : ℝ → W →ₗ[ℂ] ℂ)
      (P : ∀ V : Finset (FinitePlace F),
        CanonicalInfinitesimalCharacter F G D.smooth → K.Character V → W →ₗ[ℂ] ℂ),
      (∀ t f, L t f = piece S N d t (e f)) ∧
      (∀ V ν c f, P V ν c f = S.trace (S.part d V ν c) (e f)) ∧
      ∀ V, ram ⊆ V → ∀ f : W, LeftFixed K V (e f) →
        (∀ ν, HasSum (fun c => P V ν c f) (S.traceAt d ν (e f))) ∧
        ∀ t : ℝ, HasSum (fun ν : Shell N t => ∑' c, P V ν.val c f) (L t f) ∧
          let terms := fun a : Shell N t × K.Character V => P V a.1.val a.2 f
          Summable terms → HasSum terms (L t f)

end Langlands.Stabilization.Global
