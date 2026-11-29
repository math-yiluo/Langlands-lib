import Langlands.AlgebraicGeometry.Picard.FiniteFieldExtensionNormProof
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundlePower
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundlePullback
import Langlands.AlgebraicGeometry.Picard.OpenImmersionIdealLocalFreeness
import Langlands.AlgebraicGeometry.NoetherianApproximation.LineBundleIsoSubalgebraDescentProof
import Mathlib.RingTheory.Adjoin.Field

/-! # Comparing tensor powers after an algebraic field extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

open CocycleGluing

private theorem isGauge_of_norm {X Y : Scheme.{u}} (q : Y ⟶ X) {T : X → X.Opens}
    (Nm : ∀ U : X.Opens, Γ(Y, q ⁻¹ᵁ U) →* Γ(X, U))
    (hres : ∀ (U V : X.Opens) (hUV : U ≤ V) (f : Γ(Y, q ⁻¹ᵁ V)),
      X.presheaf.map (homOfLE hUV).op (Nm V f) =
        Nm U (Y.presheaf.map (homOfLE (q.preimage_mono hUV)).op f))
    (n : ℕ) (hpow : ∀ (U : X.Opens) (r : Γ(X, U)), Nm U (q.app U r) = r ^ n)
    {g h : ∀ i j : X, (Γ(X, T i ⊓ T j))ˣ}
    {b : ∀ i : X, (Γ(Y, q ⁻¹ᵁ T i))ˣ}
    (hb : IsGauge (pullbackCocycle q g) (pullbackCocycle q h) b) :
    IsGauge (g ^ n) (h ^ n) (fun i ↦ Units.map (Nm (T i)) (b i)) := by
  intro i j
  have he := congrArg (Nm (T i ⊓ T j)) (hb i j)
  have happ (c : ∀ i j : X, (Γ(X, T i ⊓ T j))ˣ) :
      (pullbackCocycle q c i j : Γ(Y, q ⁻¹ᵁ T i ⊓ q ⁻¹ᵁ T j)) =
        q.app (T i ⊓ T j) (c i j : Γ(X, T i ⊓ T j)) :=
    (pullbackCocycle_val q c i j).trans
      (congrArg (fun f : Γ(X, T i ⊓ T j) ⟶ Γ(Y, q ⁻¹ᵁ (T i ⊓ T j)) ↦
        f (c i j : Γ(X, T i ⊓ T j))) (q.appLE_eq_app))
  rw [happ h, happ g, map_mul, map_mul, hpow, hpow] at he
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val]
  change (h i j : Γ(X, T i ⊓ T j)) ^ n =
    X.presheaf.map (homOfLE inf_le_left).op (Nm (T i) (b i : Γ(Y, q ⁻¹ᵁ T i))) *
      (g i j : Γ(X, T i ⊓ T j)) ^ n *
    X.presheaf.map (homOfLE inf_le_right).op
      (Nm (T j) ((b j)⁻¹ : (Γ(Y, q ⁻¹ᵁ T j))ˣ))
  rw [hres, hres]
  exact he

/-- The sectionwise norm takes an isomorphism after a finite field extension to
an isomorphism of the powers of degree the extension degree. -/
theorem nonempty_tensorPow_iso_of_finiteFieldExtension
    (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (L M : LineBundle X)
    (h : Nonempty
      ((Scheme.Modules.pullback (pullback.fst f (Spec.algebraMap k K))).obj L.obj ≅
        (Scheme.Modules.pullback (pullback.fst f (Spec.algebraMap k K))).obj M.obj)) :
    Nonempty (tensorPow L.obj (Module.finrank k K) ≅ tensorPow M.obj (Module.finrank k K)) := by
  let q := pullback.fst f (Spec.algebraMap k K)
  have hframes : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (∃ e : Γ(L.obj, U), Scheme.Modules.IsFrameOn e U) ∧
      ∃ f : Γ(M.obj, U), Scheme.Modules.IsFrameOn f U := by
    intro x
    obtain ⟨U, hxU, e, he⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne L.property x
    obtain ⟨V, hxV, d, hd⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne M.property x
    exact ⟨U ⊓ V, ⟨hxU, hxV⟩, ⟨_, (he.map (homOfLE inf_le_left)).mono inf_le_left⟩,
      ⟨_, (hd.map (homOfLE inf_le_right)).mono inf_le_right⟩⟩
  choose T hT hL hM using hframes
  choose e he using hL
  choose d hd using hM
  have hcov : (⨆ i, T i) = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hT x⟩
  let g := frameCocycle e he
  let j := frameCocycle d hd
  have hg : IsCocycle g := isCocycle_of_isTransition he (isTransition_frameCocycle he)
  have hj : IsCocycle j := isCocycle_of_isTransition hd (isTransition_frameCocycle hd)
  let φL := frameIso he (isTransition_frameCocycle he) hcov
  let φM := frameIso hd (isTransition_frameCocycle hd) hcov
  obtain ⟨ψ⟩ := h
  have hglued : Nonempty (glued (pullbackCocycle q g) ≅ glued (pullbackCocycle q j)) :=
    ⟨(pullbackIso q g hcov hg).symm ≪≫ (Scheme.Modules.pullback q).mapIso φL.symm ≪≫ ψ ≪≫
      (Scheme.Modules.pullback q).mapIso φM ≪≫ pullbackIso q j hcov hj⟩
  obtain ⟨b, hb⟩ := (nonempty_iso_glued_iff (hg.pullback q) (hj.pullback q)).mp hglued
  obtain ⟨Nm, hres, hpow, _⟩ := finiteFieldExtensionNorm k K X f
  let n := Module.finrank k K
  have hnorm := isGauge_of_norm q Nm hres n hpow hb
  exact ⟨tensorPowIso φL n ≪≫ powerIso g hg hcov n ≪≫ gaugeIso _ hnorm ≪≫
    (powerIso j hj hcov n).symm ≪≫ (tensorPowIso φM n).symm⟩

/-- Over a quasi-compact and quasi-separated field scheme, an isomorphism after
an algebraic field extension implies an isomorphism after a common positive
tensor power over the ground field. -/
theorem exists_pos_tensorPow_iso_of_algebraicFieldExtension
    (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [QuasiSeparated f]
    (L M : LineBundle X)
    (h : Nonempty
      ((Scheme.Modules.pullback (pullback.fst f (Spec.algebraMap k K))).obj L.obj ≅
        (Scheme.Modules.pullback (pullback.fst f (Spec.algebraMap k K))).obj M.obj)) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (tensorPow L.obj n ≅ tensorPow M.obj n) := by
  let b := Spec.algebraMap k K
  obtain ⟨T, hT, _, he⟩ := NoetherianApproximation.lineBundleIsoSubalgebraDescent
    (A := K) f L.obj M.obj L.property M.property (pullback.fst f b) (pullback.snd f b)
    (IsPullback.of_hasPullback f b) h ∅
  have : FiniteDimensional k T := by
    obtain ⟨s, hs⟩ := hT
    rw [← hs]
    exact ((Submodule.fg_iff_finiteDimensional _).mp (fg_adjoin_of_finite
      s.finite_toSet (fun a _ ↦ Algebra.IsIntegral.isIntegral a))).of_subalgebra_toSubmodule
  let : Field T := fieldOfFiniteDimensional k T
  let c := Spec.algebraMap k T
  have hi := he (pullback.fst f c) (pullback.snd f c) (IsPullback.of_hasPullback f c)
  exact ⟨_, Module.finrank_pos, nonempty_tensorPow_iso_of_finiteFieldExtension k T f L M hi⟩

/-- Isomorphism of line bundles over an algebraic field extension gives an
isomorphism of common positive tensor powers over the ground field. -/
def AlgebraicFieldExtensionLineBundlePowersStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [QuasiSeparated f]
    (L M : LineBundle X),
    Nonempty ((Scheme.Modules.pullback (pullback.fst f (Spec.algebraMap k K))).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst f (Spec.algebraMap k K))).obj M.obj) →
    ∃ n : ℕ, 0 < n ∧ Nonempty (tensorPow L.obj n ≅ tensorPow M.obj n)

theorem algebraicFieldExtensionLineBundlePowers : AlgebraicFieldExtensionLineBundlePowersStatement.{u} := by
  intro k K _ _ _ _ X f _ _ L M
  exact exists_pos_tensorPow_iso_of_algebraicFieldExtension k K f L M

end Langlands.AlgebraicGeometry.Picard
