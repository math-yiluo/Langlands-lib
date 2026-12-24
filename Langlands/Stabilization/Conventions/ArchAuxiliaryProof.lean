import Langlands.Stabilization.Conventions.ArchAuxiliaryStatement
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction

/-! # Smooth descent of auxiliary tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Stabilization.Conventions
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean
open Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
universe u

private theorem lift_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {π : X → Y} (ho : IsOpenMap π) (hs : Function.Surjective π)
    {K : Set Y} (hK : IsCompact K) : ∃ L : Set X, IsCompact L ∧ K ⊆ π '' L := by
  choose N hNc hN using fun x : X => exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => π '' interior (N x))
    (fun x => ho _ isOpen_interior) (fun y _ => by
      obtain ⟨x, rfl⟩ := hs y
      exact Set.mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hN x), rfl⟩)
  refine ⟨⋃ x ∈ t, N x, t.isCompact_biUnion (fun x _ => hNc x), ?_⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
  obtain ⟨z, hz, rfl⟩ := hyx
  exact ⟨z, Set.mem_biUnion hx (interior_subset hz), rfl⟩

section
variable {F : Type u} [RCLike F] {H J K V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
    {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (S : StableData E) (T : StableData B)
    (W U : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [ChartedSpace W (rationalPoints J)] [ChartedSpace U (rationalPoints V)]

private theorem arch_glue (a : rationalPoints H ≃ₜ rationalPoints K)
    (w : rationalPoints J → rationalPoints V → ℂˣ)
    (h₁ : ∀ p q, a (E.project p) = B.project q → ∀ c,
      w (E.includeCenter c * p) q = S.χ c * w p q)
    (h₂ : ∀ p q, a (E.project p) = B.project q → ∀ c,
      w p (B.includeCenter c * q) = (T.χ c)⁻¹ * w p q)
    (hs : HasSmoothAuxiliaryLifts E B W U a w) :
    ∃ e : auxiliaryTests S W →ₗ[ℂ] auxiliaryTests T U,
      ∀ f p q, a (E.project p) = B.project q → (e f).val q = (w p q : ℂ) * f.val p := by
  have lift (q : rationalPoints V) : ∃ p, a (E.project p) = B.project q := by
    obtain ⟨p, hp⟩ := E.project_surjective (a.symm (B.project q))
    exact ⟨p, a.eq_symm_apply.mp hp⟩
  choose r hr using lift
  let g (f : auxiliaryTests S W) (q : rationalPoints V) := (w (r q) q : ℂ) * f.val (r q)
  have eqn (f : auxiliaryTests S W) (p q) (h : a (E.project p) = B.project q) :
      g f q = (w p q : ℂ) * f.val p := by
    have ker : r q * p⁻¹ ∈ E.project.ker := by
      rw [MonoidHom.mem_ker, map_mul, a.injective ((hr q).trans h.symm), map_inv, mul_inv_cancel]
    rw [E.project_ker] at ker
    obtain ⟨c, hc⟩ := ker
    have he : r q = E.includeCenter c * p := by rw [hc, inv_mul_cancel_right]
    unfold g
    rw [he, h₁ p q h, f.property.2.1, Units.val_mul]
    calc
      _ = ((S.χ c : ℂ) * ((S.χ c)⁻¹ : ℂˣ).val) * ((w p q : ℂ) * f.val p) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  have mem (f : auxiliaryTests S W) : g f ∈ auxiliaryTests T U := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      obtain ⟨s, e, h, k⟩ := hs q
      have hm : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ × ℂ => z.1 * z.2) :=
        (contDiff_fst.mul contDiff_snd).contMDiff
      have hg := k.prodMk_space ((f.property.1 (s q)).comp q h)
      apply ((hm _).comp q hg).congr_of_eventuallyEq
      exact e.mono fun y hy => eqn f (s y) y hy
    · intro c q
      have k : B.includeCenter c ∈ B.project.ker := by rw [B.project_ker]; exact ⟨c, rfl⟩
      have e : a (E.project (r q)) = B.project (B.includeCenter c * q) := by
        rw [map_mul, MonoidHom.mem_ker.mp k, one_mul, hr]
      rw [eqn f _ _ e, h₂ _ _ (hr q), Units.val_mul, mul_assoc]
    · obtain ⟨L, hL, h⟩ := f.property.2.2
      refine ⟨a '' L, hL.image a.continuous, fun q hq => ⟨_, h (r q) ?_, hr q⟩⟩
      intro z
      exact hq (by simp [g, z])
  refine ⟨{ toFun := fun f => ⟨g f, mem f⟩
            map_add' := ?_
            map_smul' := ?_ }, eqn⟩
  · intro f h
    apply Subtype.ext
    funext q
    exact mul_add _ _ _
  · intro z f
    apply Subtype.ext
    funext q
    exact mul_left_comm _ _ _
end

theorem archAuxiliary : ArchAuxiliaryStatement.{u} := by
  intro F _ H J _ _ _ _ θ φ E S W _ _ _
  constructor
  · intro f
    let : LocallyCompactSpace (rationalPoints J) := rationalPoint_locallyCompactSpace F J
    let : LocallyCompactSpace (rationalPoints H) := rationalPoint_locallyCompactSpace F H
    let : T2Space (rationalPoints H) := rationalPoint_t2Space F H
    have ho : IsOpenMap E.project := MonoidHom.isOpenMap_of_sigmaCompact E.project E.project_surjective E.continuous_project
    have comm := fun c p => Subgroup.mem_center_iff.mp (E.central.map_mem_center c) p
    constructor
    · rintro ⟨hf, cf, K, hK, sf⟩
      obtain ⟨L, hL, hKL⟩ := lift_compact ho E.project_surjective hK
      refine ⟨hf, fun c p => ?_, L, hL, fun p hp => ?_⟩
      · rw [comm c p, cf, mul_comm]
      obtain ⟨q, hq, hqp⟩ := hKL (sf p hp)
      have ker : q * p⁻¹ ∈ E.project.ker := by
        rw [MonoidHom.mem_ker, map_mul, hqp, map_inv, mul_inv_cancel]
      rw [E.project_ker] at ker
      obtain ⟨c, hc⟩ := ker
      exact ⟨c, by rw [hc, inv_mul_cancel_right]; exact hq⟩
    · rintro ⟨hf, cf, L, hL, sf⟩
      refine ⟨hf, fun c p => ?_, E.project '' L, hL.image E.continuous_project, fun p hp => ?_⟩
      · rw [← comm c p, cf, mul_comm]
      obtain ⟨c, hc⟩ := sf p hp
      have k : E.includeCenter c ∈ E.project.ker := by rw [E.project_ker]; exact ⟨c, rfl⟩
      exact ⟨_, hc, by rw [map_mul, MonoidHom.mem_ker.mp k, one_mul]⟩
  intro K V _ _ _ _ σ ψ B T U _ _ _ a w h₁ h₂ hs ht
  obtain ⟨e, he⟩ := arch_glue S T W U a w h₁ h₂ hs
  obtain ⟨b, hb⟩ := arch_glue T S U W a.symm (fun q p => (w p q)⁻¹)
    (fun q p h c => by rw [h₂ p q (a.symm_apply_eq.mp h).symm, mul_inv, inv_inv])
    (fun q p h c => by rw [h₁ p q (a.symm_apply_eq.mp h).symm, mul_inv]) ht
  have left (f : auxiliaryTests S W) : b (e f) = f := by
    apply Subtype.ext
    funext p
    obtain ⟨q, h⟩ := B.project_surjective (a (E.project p))
    rw [hb _ q p (a.symm_apply_eq.mpr h), he _ p q h.symm, ← mul_assoc, Units.inv_mul, one_mul]
  have right (g : auxiliaryTests T U) : e (b g) = g := by
    apply Subtype.ext
    funext q
    obtain ⟨p, h⟩ := E.project_surjective (a.symm (B.project q))
    rw [he _ p q (a.eq_symm_apply.mp h), hb _ q p h.symm, ← mul_assoc, Units.mul_inv, one_mul]
  let l : auxiliaryTests S W ≃ₗ[ℂ] auxiliaryTests T U :=
    LinearEquiv.ofLinearMap e b (LinearMap.ext (fun g => right g)) (LinearMap.ext (fun f => left f))
  refine ⟨l, ⟨he, l.symm.dualMap, ?_, ?_⟩, ?_⟩
  · intro δ f
    change δ (l.symm (l f)) = δ f
    rw [l.symm_apply_apply]
  · intro d hd
    apply LinearEquiv.ext
    intro δ
    apply LinearMap.ext
    intro g
    change d δ g = δ (l.symm g)
    simpa using hd δ (l.symm g)
  · intro e' h
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    funext q
    obtain ⟨p, hp⟩ := E.project_surjective (a.symm (B.project q))
    exact (h.1 f p q (a.eq_symm_apply.mp hp)).trans (he f p q (a.eq_symm_apply.mp hp)).symm

end Langlands.Stabilization.Conventions
