import Langlands.Endoscopy.MW.MatrixNormalizer
import Langlands.Endoscopy.MW.MatrixTripletProof
import Langlands.Ngo.Endoscopy.NormalizerProof

/-! # Comparing a normalizing lift with the conjugated pinned Weil lift -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open private Langlands.Ngo.DualNormalizer.connected_actions from Langlands.Ngo.Endoscopy.NormalizerProof

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Data Parameter SimultaneousTransfer Nonstandard
attribute [local instance] geometricAffine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace MatrixNormalizer

variable {A H T W : Type} [Group A] [Group H] [Group T] [Group W]

private theorem normalizes_kernel (L : Subgroup (A × W)) (g : A) (w : W)
    (hg : (g, w) ∈ L) (u : A) :
    (u, (1 : W)) ∈ L ↔ (g * u * g⁻¹, (1 : W)) ∈ L := by
  constructor
  · intro hu
    have h : (g * u * g⁻¹, w * 1 * w⁻¹) ∈ L :=
      L.mul_mem (L.mul_mem hg hu) (L.inv_mem hg)
    rwa [mul_one, mul_inv_cancel] at h
  · intro hu
    have h : (g⁻¹ * (g * u * g⁻¹) * g, w⁻¹ * 1 * w) ∈ L :=
      L.mul_mem (L.mul_mem (L.inv_mem hg) hu) hg
    rwa [mul_one, inv_mul_cancel, mul_assoc g u, inv_mul_cancel_left, mul_assoc,
      inv_mul_cancel, mul_one] at h

private theorem normalizes_of_action (J : T →* A) (g : A) (e : MulAut T)
    (he : ∀ t, g * J t * g⁻¹ = J (e t)) : g ∈ Subgroup.normalizer J.range := by
  intro u
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e t, (he t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨e.symm t, (MulAut.conj g).injective ?_⟩
    rw [MulAut.conj_apply, he, e.apply_symm_apply, ht, MulAut.conj_apply]

private theorem normalizes_of_comp (R : H →* A) (hR : Function.Injective R) (j : T →* H)
    (y : H) (hy : R y ∈ Subgroup.normalizer (R.comp j).range) :
    y ∈ Subgroup.normalizer j.range := by
  have iff_mem (u : H) : u ∈ j.range ↔ R u ∈ (R.comp j).range := by
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, hR ht⟩
  intro u
  change u ∈ j.range ↔ y * u * y⁻¹ ∈ j.range
  rw [iff_mem, iff_mem, map_mul, map_mul, map_inv]
  exact hy (R u)

private theorem conjugations_commute (g s c u : A) (hc : s * g * s⁻¹ = c * g)
    (hu : (g * (s * u * s⁻¹) * g⁻¹) * c = c * (g * (s * u * s⁻¹) * g⁻¹)) :
    s * (g * u * g⁻¹) * s⁻¹ = g * (s * u * s⁻¹) * g⁻¹ := by
  calc
    _ = (s * g * s⁻¹) * (s * u * s⁻¹) * (s * g * s⁻¹)⁻¹ := by group
    _ = c * (g * (s * u * s⁻¹) * g⁻¹) * c⁻¹ := by rw [hc]; group
    _ = _ := by rw [← hu, mul_inv_cancel_right]

private theorem remove_star (a v b : A) (h : Commute a⁻¹ (v * b)) (hb : Commute a b) :
    Commute a v := by
  apply Commute.inv_left_iff.mp
  suffices a⁻¹ * v * b = v * a⁻¹ * b from mul_right_cancel this
  rw [mul_assoc, h.eq, mul_assoc, ← hb.inv_left.eq, ← mul_assoc]

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
  [TopologicalSpace W] {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
  (C : MatrixChart d ρ θ) (x : DualPoints d)

private theorem torusAt_apply (t : DualTorus (pinningDatum d)) :
    C.torusAt x t = C.R.rationalMatrix x * C.R.rationalMatrix (dualSection (pinningDatum d) t) *
      (C.R.rationalMatrix x)⁻¹ := by
  rw [MatrixChart.torusAt, MonoidHom.comp_apply, MatrixRepresentation.rationalMatrix_restrict,
    comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv]
  rfl

private theorem torusAt_injective : Function.Injective (C.torusAt x) := by
  intro u v h
  rw [torusAt_apply, torusAt_apply] at h
  exact dualSection_injective (pinningDatum d) (C.faithful (mul_left_cancel (mul_right_cancel h)))

private theorem weyl_component (w : W) (g : ComplexGL C.L.n) (hg : (g, w) ∈ C.L.group)
    (hn : g ∈ Subgroup.normalizer (C.torusAt x).range) :
    ∃ v : (pinningDatum d).datum.weylGroup, ∀ t,
      g * C.torusAt x t * g⁻¹ = C.torusAt x
        (dualAction (pinningDatum d) (v.val * (pinningStar d (ρ w)).val) t) := by
  let P := pinningDatum d
  let X := C.R.rationalMatrix x
  let R := (MulAut.conj X).toMonoidHom.comp C.R.rationalMatrix
  let σ := X * C.σ w * X⁻¹
  let b := pinningStar d (ρ w)
  have hR : Function.Injective R := (MulAut.conj X).injective.comp C.faithful
  have hj : C.torusAt x = R.comp (dualSection P) := MonoidHom.ext (torusAt_apply C x)
  have hσ (t : DualTorus P) : σ * C.torusAt x t * σ⁻¹ = C.torusAt x (dualAction P b.val t) := by
    rw [torusAt_apply, torusAt_apply]
    calc
      _ = X * (C.σ w * C.R.rationalMatrix (dualSection P t) * (C.σ w)⁻¹) * X⁻¹ := by
        dsimp only [σ, X, P]
        group
      _ = _ := by
        rw [C.weil]
        exact congrArg (fun u => X * C.R.rationalMatrix u * X⁻¹) (dualPointAction_section P b t)
  have hX : (X, (1 : W)) ∈ C.L.group := by
    change X ∈ C.L.dual
    rw [C.dual_eq]
    exact ⟨x, rfl⟩
  have hg' : (X⁻¹ * g * X, w) ∈ C.L.group := by
    have h : (X⁻¹ * g * X, (1 : W)⁻¹ * w * 1) ∈ C.L.group :=
      C.L.group.mul_mem (C.L.group.mul_mem (C.L.group.inv_mem hX) hg) hX
    rwa [inv_one, one_mul, mul_one] at h
  obtain ⟨y, hy⟩ := (C.mem _ _).mp hg'
  have hfactor : R y = g * σ⁻¹ := by
    change X * C.R.rationalMatrix y * X⁻¹ = _
    rw [hy]
    dsimp only [σ]
    group
  have hny : R y ∈ Subgroup.normalizer (C.torusAt x).range := by
    rw [hfactor]
    exact Subgroup.mul_mem _ hn (Subgroup.inv_mem _ (normalizes_of_action _ σ _ hσ))
  rw [hj] at hny
  obtain ⟨v, hv⟩ := (Langlands.Ngo.DualNormalizer.connected_actions P).1 y
    (normalizes_of_comp R hR _ y hny)
  have hact (t : DualTorus P) : R y * C.torusAt x t * (R y)⁻¹ =
      C.torusAt x (dualAction P v.val t) := by
    rw [hj]
    have ha := congrArg R (hv t)
    rw [map_mul, map_mul, map_inv] at ha
    exact ha
  refine ⟨v, fun t => ?_⟩
  rw [map_mul, MulAut.mul_apply, ← hact, ← hσ, hfactor]
  group

end MatrixNormalizer

open MatrixNormalizer in
theorem matrixNormalizer : MatrixNormalizerStatement := by
  intro F _ G _ _ d θ W _ _ ρ C a D x B hB hs w g hg hn
  let P := pinningDatum d
  let b : RootPairing.Aut P.datum := (pinningStar d (ρ w)).val
  let p : RootPairing.Aut P.datum := (pinnedTwist d θ).val
  have hdual : g ∈ Subgroup.normalizer C.L.dual :=
    fun u => normalizes_kernel C.L.group g w (D.le hg) u
  have hle := (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.centralizer_le_normalizer
    B.carrier)).mp (Subgroup.normal_subgroupOf_centralizer_normalizer _)
  have hcent := hle hn
  have hJ : g ∈ Subgroup.normalizer (C.torusAt x).range := by
    rw [hB]
    exact Subgroup.inf_normalizer_le_normalizer_inf ⟨hdual, hcent⟩
  obtain ⟨v, hv⟩ := weyl_component C x w g (D.le hg) hJ
  refine ⟨v, ?_, hv⟩
  have hstar : Commute p b := congrArg Subtype.val (pinnedTwist.star d θ (ρ w)).eq
  refine remove_star p v.val b ?_ hstar
  change p⁻¹ * (v.val * b) = v.val * b * p⁻¹
  apply Ngo.DualNormalizer.action_faithful P
  intro t
  apply torusAt_injective C x
  have hc : D.s * g * D.s⁻¹ = D.cocycle w * g := congrArg Prod.fst (D.conj _ hg)
  have hmem : g * (D.s * C.torusAt x t * D.s⁻¹) * g⁻¹ ∈ C.L.dual := by
    apply (hdual _).mp
    rw [hs]
    have hsub : (C.torusAt x).range ≤ C.L.dual := hB.le.trans inf_le_left
    exact hsub ⟨_, rfl⟩
  have hcomm := conjugations_commute g D.s (D.cocycle w) (C.torusAt x t) hc
    (Subgroup.mem_centralizer_iff.mp (D.isCocycle.2.1 w).2 _ hmem)
  rw [hv, hs, hs, hv] at hcomm
  rw [map_mul, MulAut.mul_apply, map_mul (dualAction P) (v.val * b), MulAut.mul_apply]
  exact hcomm

end Langlands.Endoscopy.MW
