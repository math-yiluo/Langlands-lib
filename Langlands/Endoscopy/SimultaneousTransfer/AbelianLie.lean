import Langlands.Endoscopy.SimultaneousTransfer.LieChart
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.SimultaneousTransfer.AbelianLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u v
variable (V : Type v) [TopologicalSpace V]

/-- Orbital evaluation for the trivial adjoint action. -/
abbrev points : Tests.{v,v} where
  Test := SchwartzBruhat V
  haar := measureFrame
  Index := V
  orbital x := { toFun f := f x
                 map_add' _ _ := rfl
                 map_smul' _ _ := rfl }

def classes : SchwartzBruhat V ≃ₗ[ℂ] (points V).Q :=
  LinearEquiv.ofBijective (points V).classOf <| by
    refine ⟨?_, Submodule.mkQ_surjective _⟩
    intro f g h
    apply Subtype.ext
    funext x
    exact congrArg ((points V).eval x) h

variable {V} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [IsModuleTopology F V] [ContinuousSMul F V] [MeasurableSpace V] [BorelSpace V]
  (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F V}
  (hs : B.IsSymm) (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure V)

/-- The actual Fourier transform transported to the orbital quotient. -/
def action : GermAction.{v,v,0} (points V) where
  H := Unit
  action := Representation.trivial ℂ Unit _
  near := (𝓝 (0 : V) : Filter V)
  hat := (classes V).toLinearMap.comp
    ((pairingFourierSB ψ hs hn μ).comp (classes V).symm.toLinearMap)
  regular := ⊤
  stable := by intros; trivial
  zeroGerm := by intro _ _ h; exact h
  commute := by intros; rfl

omit [ContinuousSMul F V] in
theorem hat_class (f : SchwartzBruhat V) :
    (action ψ hs hn μ).hat (classes V f) = classes V (pairingFourierSB ψ hs hn μ f) := by
  change classes V (pairingFourierSB ψ hs hn μ ((classes V).symm (classes V f))) = _
  rw [LinearEquiv.symm_apply_apply]

def chart : (action ψ hs hn μ).LieChart F V where
  ψ := ψ
  form := B
  symmetric := hs
  nonsingular := hn
  μ := μ
  cusp := ⊤
  fourier := by intros; trivial
  dilate := by intros; trivial
  project := (classes V).toLinearMap.comp (Submodule.subtype ⊤)
  onto := fun x => ⟨⟨(classes V).symm x, trivial⟩, (classes V).apply_symm_apply x⟩
  index s x := (s⁻¹ • (x : V) : V)
  tendsto := by
    intro s
    change Tendsto (fun x : V => (↑s⁻¹ : F) • x) (𝓝 (0 : V)) (𝓝 (0 : V))
    have h : Continuous (fun x : V => (↑s⁻¹ : F) • x) := continuous_const.smul continuous_id
    simpa only [smul_zero] using h.tendsto 0
  scale _ _ := 1
  row := by
    intro s f
    exact Eventually.of_forall fun x => (one_mul _).symm
  U := Set.univ
  neighborhood := univ_mem
  compare := by
    intro f _
    exact Eventually.of_forall fun x => congrArg ((points V).eval x) (hat_class ψ hs hn μ f.val)

/-- Evaluation at zero detects the germ. Its Fourier density is constant one. -/
def expansion : (chart ψ hs hn μ).Expansion where
  germs := {
    ell := Set.univ
    isOpen := isOpen_univ
    cuspidal := le_top
    n := 1
    orbital := fun _ => { toFun f := f.val (0 : V)
                          map_add' _ _ := rfl
                          map_smul' _ _ := rfl }
    detect := by
      intro f hf
      apply ((action ψ hs hn μ).germ_zero _).mpr
      have h : f.val (0 : V) = 0 := hf 0
      change ∀ᶠ x in 𝓝 (0 : V), f.val x = 0
      simpa only [h] using ((IsLocallyConstant.iff_eventually_eq _).mp f.val.locallyConstant 0)
    density := by
      intro i
      refine ⟨fun _ => 1, fun f => ?_⟩
      have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
      have : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F V
      change IntegrableOn (fun x => (1 : ℂ) * f.val x) Set.univ μ.measure ∧
        pairingFourierSB ψ hs hn μ f.val 0 = ∫ x in Set.univ, (1 : ℂ) * f.val x ∂μ.measure
      constructor
      · simpa using (f.val.continuous.integrable_of_hasCompactSupport (μ := μ.measure)
          f.val.hasCompactSupport)
      · simp [pairingFourierSB_apply] }
  regular := by intros; trivial

def realization [ZeroDimensionalSpace V] : (action ψ hs hn μ).Realization.{u,v,0,v,v} F where
  space := V
  chart := chart ψ hs hn μ
  expansion := expansion ψ hs hn μ

theorem approximate [ZeroDimensionalSpace V] (f : SchwartzBruhat V) {U : Set V}
    (hU : U ∈ 𝓝 (0 : V)) :
    ∃ g : SchwartzBruhat V, Function.support g ⊆ U ∧
      ∀ᶠ x in 𝓝 (0 : V), pairingFourierSB ψ hs hn μ g x = f x := by
  let P := action ψ hs hn μ
  obtain ⟨g, hg, he⟩ := (expansion ψ hs hn μ).germs.approximate hU (P.germ (classes V f))
  change Function.support g.val ⊆ Set.univ ∩ U at hg
  refine ⟨g.val, fun x hx => (hg hx).2, ?_⟩
  change P.germ (classes V (pairingFourierSB ψ hs hn μ g.val)) = P.germ (classes V f) at he
  rw [← sub_eq_zero, ← map_sub, P.germ_zero] at he
  filter_upwards [he] with x hx
  rw [map_sub, sub_eq_zero] at hx
  exact hx

end Langlands.Endoscopy.SimultaneousTransfer.AbelianLie
