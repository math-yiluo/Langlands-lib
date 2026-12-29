import Langlands.Stabilization.Spectral.Examples.GLProjection
import Langlands.Stabilization.Spectral.Examples.GLSharpProof
import Langlands.Stabilization.Spectral.Theorem.FinerProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Examples

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Geometric GroupScheme
  TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp Theorem

universe v w v' w' u t z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  {T : TraceAction A M} {B : TensorSystem T (places ram)} {R : DiscreteTests K B}
  {V : Finset (FinitePlace F)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}

namespace GLPair

variable {W : PairTransfer R E ν c} {d : I → ℂ} (X : GLPair W d)

private theorem unique (hv : A.Large (places V)) {χ ψ : A.C (places V)}
    (hx : X.Matches χ.val) (hy : X.Matches ψ.val) : χ = ψ := by
  apply A.unique_of_large Finset.Subset.rfl hv
  funext u
  have hh (ξ : A.C (places V)) :
      (A.component ξ u).comp (rational (D.localTwist u)) = 1 := by
    rw [A.extends_omega]
    apply MonoidHom.ext
    intro x
    simp [Sharp.omega, X.trivial]
  exact (glSharp X.positive (X.chart u)).2.2.2.2.2.1 _ _ _ (hh χ) (hh ψ) (hx u) (hy u)

private theorem translate_scalar (π : AdelicOmegaRep.{0,v} D) (g : AdelicGroupPoints F G)
    (α : ℂ) (hg : ∀ v, π.rho g v = α • v) (f h : D.Test)
    (he : ∀ y, h.val y = f.val (g⁻¹ * y)) : π.character h = α * π.character f := by
  apply π.character_of_integrated_smul
  apply ContinuousLinearMap.ext
  intro v
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  change l (π.integrated h v) = l (α • π.integrated f v)
  rw [map_smul, AdelicOmegaRep.integrated, AdelicOmegaRep.integrated,
    (π.integrals h).choose_spec.2, (π.integrals f).choose_spec.2, smul_eq_mul,
    ← integral_mul_left_eq_self (fun y => h.val y * l (π.rho y v)) g, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [he, inv_mul_cancel_left, map_mul, mul_apply_eq_comp, hg, map_smul,
    smul_eq_mul, mul_left_comm]

private theorem assemble (χ : A.C (places V)) (hx : X.Matches χ.val)
    (x : Displayed D (places V)) (s : ∀ u : ↥(places V), (AtPlace F u)ˣ)
    (b : ∀ u : ↥(places V), rationalPoints (GaloisPointComparison.baseChanged F (AtPlace F u) G))
    (hs : ∀ u : ↥(places V), (X.chart u).Root (s u) (x u))
    (hb : ∀ u : ↥(places V), (X.chart u).IsScalar (s u) (b u)) :
    ∃ g : AdelicGroupPoints F G,
      (∀ u : ↥(places V), atPlace F G u g = AdelicTwist.localPoints G u (b u)) ∧
      (∀ u ∉ places V, atPlace F G u g = 1) ∧
      ∀ v, (S.rep X.index).rho g v = (A.evalAt χ x : ℂ)⁻¹ • v := by
  let π := S.rep X.index
  let α (u : ↥(places V)) := (A.component χ u (x u) : ℂ)⁻¹
  have build (U : Finset ↥(places V)) :
      ∃ g : AdelicGroupPoints F G,
        (∀ u ∈ U, atPlace F G u.val g = AdelicTwist.localPoints G u (b u)) ∧
        (∀ w, (∀ u ∈ U, w ≠ u.val) → atPlace F G w g = 1) ∧
        ∀ v, π.rho g v = (∏ u ∈ U, α u) • v := by
    induction U using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp, by simp⟩
    | @insert u U hu ih =>
      obtain ⟨g, hi, ho, hr⟩ := ih
      let a := AdelicTwist.localPoints G u (b u)
      refine ⟨ofPlace F G u a * g, ?_, ?_, ?_⟩
      · intro r hr'
        rw [map_mul]
        rcases Finset.mem_insert.mp hr' with rfl | hr'
        · rw [atPlace_ofPlace_same, ho _ (fun j hj e => hu ((show j = r from Subtype.ext e.symm) ▸ hj)), mul_one]
        · have hne : r.val ≠ u.val := fun e => hu (Subtype.ext e ▸ hr')
          rw [atPlace_ofPlace_of_ne F G _ _ hne, one_mul, hi r hr']
      · intro w hw
        rw [map_mul, atPlace_ofPlace_of_ne F G _ _ (hw u (Finset.mem_insert_self ..)),
          ho _ (fun j hj => hw j (Finset.mem_insert_of_mem hj)), one_mul]
      · intro v
        have hh : A.component χ u (x u) = X.central u (s u) := hx u _ _ (hs u)
        have he : α u = (X.central u (s u) : ℂ) := by
          have he' : (X.central u (s u))⁻¹ = X.central u (s u) :=
            inv_eq_iff_mul_eq_one.mpr (by rw [← pow_two, X.quadratic])
          unfold α
          rw [hh, ← Units.val_inv_eq_inv_val, he']
        rw [map_mul, mul_apply_eq_comp, hr, Finset.prod_insert hu, he, mul_smul]
        exact X.scalar u _ _ (hb u) _
  obtain ⟨g, hi, ho, hr⟩ := build Finset.univ
  refine ⟨g, fun u => hi u (Finset.mem_univ _), ?_, ?_⟩
  · exact fun u hu => ho u (fun j _ e => hu (e.symm ▸ j.property))
  · intro v
    change π.rho g v = _
    rw [hr]
    simp [α, GlobalAction.evalAt, Finset.prod_inv_distrib]

private theorem root_trace (χ : A.C (places V)) (hx : X.Matches χ.val)
    (f : D.Test) (hf : IsUnitOff K.L V f.val) (x : Displayed D (places V))
    (s : ∀ u : ↥(places V), (AtPlace F u)ˣ)
    (hs : ∀ u : ↥(places V), (X.chart u).Root (s u) (x u)) :
    (S.rep X.index).character (W.move x f) =
      (A.evalAt χ x : ℂ)⁻¹ * (S.rep X.index).character f := by
  choose b hb using fun u : ↥(places V) => (X.chart u).scalar_exists (s u)
  obtain ⟨g, hi, ho, hr⟩ := X.assemble χ hx x s b hs hb
  apply translate_scalar _ g _ hr
  intro y
  apply X.pullback x s hs f hf
  · intro u
    rw [map_mul, map_inv, hi u, map_mul, map_inv, MulEquiv.symm_apply_apply]
    exact (X.chart u).root_action (hb u) (hs u) _
  · intro u hu
    rw [map_mul, map_inv, ho u hu, inv_one, one_mul]

private theorem representative (x : Displayed D (places V)) :
    ∃ (a : Displayed D (places V)) (s : ∀ u : ↥(places V), (AtPlace F u)ˣ),
      (∀ u : ↥(places V), (X.chart u).Root (s u) (a u)) ∧
      A.classOf (places V) x = A.classOf (places V) a := by
  choose s a p ha he using fun u : ↥(places V) => (X.chart u).generate X.positive (x u)
  refine ⟨a, s, ha, ?_⟩
  have hc : A.coordinates (places V) x = A.coordinates (places V) a := by
    funext u
    change (A.action u).quotientMap (x u) = (A.action u).quotientMap (a u)
    have hq : rational (D.localTwist u) (p u) ∈ (A.action u).quotientMap.ker := by
      rw [(A.action u).kernel]
      exact ⟨p u, rfl⟩
    rw [he u, map_mul, MonoidHom.mem_ker.mp hq, mul_one]
  simp only [GlobalAction.classOf, MonoidHom.comp_apply, hc]

end GLPair

theorem glProjection : GLProjectionStatement.{v,w,v',w',u,t,z} := by
  intro F _ _ G _ _ _ D K ram I S A M _ _ _ T B R E V ν c W d X P N hm hE hp hr hv
  obtain ⟨χ, hχ⟩ := X.extension
  have matchχ : X.Matches χ.val := hχ
  refine ⟨⟨χ, matchχ, fun ψ hψ => X.unique hv hψ matchχ⟩, ?_⟩
  have value (f : D.Test) (hf : IsUnitOff K.L V f.val) :
      P.value K V ν c f 0 = (S.rep X.index).character f := by
    rw [← (hm.2 V hr ν c f).2, S.trace_part, X.discrete]
    rw [tsum_eq_single X.index]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi]
  intro f hf
  have proj (ξ : A.C (places V)) (s : A.PrintedLifts (places V)) :
      W.printed P ξ f s = if X.Matches ξ.val then P.value K V ν c f 0 else 0 := by
    have H := finer W P N hE hp hr hv ξ f hf
    obtain ⟨r⟩ := H.1
    have hh (x : Displayed D (places V)) :
        W.translate P ξ f x =
          ((A.evalAt ξ / A.evalAt χ) x : ℂ) * P.value K V ν c f 0 := by
      obtain ⟨a, z, ha, he⟩ := X.representative x
      rw [H.2.2.1 x a he, A.ratio_class ξ χ x a he, PairTransfer.translate,
        value _ (W.unit a f hf), X.root_trace χ matchχ f hf a z ha,
        value f hf, MonoidHom.div_apply, Units.val_div_eq_div_val, div_eq_mul_inv, mul_assoc]
    have same : X.Matches ξ.val ↔ χ = ξ :=
      ⟨fun h => X.unique hv matchχ h, fun h => h ▸ matchχ⟩
    change A.printedMean (places V) _ = _
    rw [A.mean_comparison _ H.2.2.1 s r]
    let _ := Fintype.ofFinite (A.HV (places V))
    have hmean := A.mean_ratio hv ξ χ r
    unfold GlobalAction.mean at hmean ⊢
    simp only [hh]
    rw [← Finset.sum_mul, ← mul_assoc, hmean, same, ite_mul, one_mul, zero_mul]
  refine ⟨value f hf, proj, ?_⟩
  intro g hg
  have H := finer W P N hE hp hr hv χ f hf
  obtain ⟨s⟩ := H.2.2.2.2.1
  have hs := H.2.2.2.2.2.2 s g hg
  rw [proj, ite_eq_left matchχ, value f hf] at hs
  rw [hs, PairTransfer.selected, GLPair.selectedData]
  congr 1
  apply Finset.filter_congr
  intro j hj
  constructor
  · intro he
    rw [he]
    exact matchχ
  · intro hj'
    have hl : places (ram ∪ E.r j) ⊆ places V :=
      Finset.disjSum_mono Finset.Subset.rfl (Finset.union_subset hr ((E.level V hr j).mp hj))
    exact congrArg Subtype.val
      (X.unique hv (χ := A.raiseLevel hl (W.data j).character) hj' matchχ)

end Langlands.Stabilization.Spectral.Examples
