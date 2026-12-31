import Langlands.Stabilization.Descent.DescentLocalClass

/-! # Passage to the central quotient in the second parameter map -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy Endoscopy.Data Endoscopy.MW Endoscopy.Nonstandard Endoscopy.Generic Endoscopy.Parameter

namespace DescentChart

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (R : DescentChart L) {ι : Type} {V : ι → Type} [∀ i, Group (V i)]
  [∀ i, TopologicalSpace (V i)] (f : ∀ i, V i →ₜ* W)
  {D : BasedDatum.{0,0,0}} {s : W →* MulAut (dualCentre D)}
  (C : CentreCoordinates D s L.toMatrixLGroup)

private theorem coordinate_map (hz : center L.toMatrixLGroup ≤ R.j.range) :
    ∃ k : dualCentre D →* R.T, ∀ z, R.j (k z) = (C.equiv z).val := by
  choose t ht using fun z : dualCentre D => hz (C.equiv z).property
  refine ⟨MonoidHom.mk' t ?_, ht⟩
  intro a b
  apply R.faithful
  rw [map_mul, ht, ht, ht, map_mul]
  rfl

private theorem local_boundary_iff (k : dualCentre D →* R.T)
    (hk : ∀ z, R.j (k z) = (C.equiv z).val) (z : centralCocycles D s) :
    R.localClass f (k ∘ z.val) = 1 ↔ LocallyTrivial f D s z := by
  have hact (w : W) (b : dualCentre D) : k (s w b) = R.σ w (k b) := by
    apply R.faithful
    rw [hk, R.action, hk]
    exact C.action (R.r w, w) (R.above w) b
  have hinj : Function.Injective k := by
    intro a b h
    apply C.equiv.injective
    apply Subtype.ext
    rw [← hk, ← hk, h]
  change ((k ∘ z.val : W → R.T) : R.AmbientClasses f) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · intro h i
    obtain ⟨t, ht, e⟩ := h i
    let b := C.equiv.symm ⟨R.j t, (R.kerP t).mp ht⟩
    have hb : k b = t := R.faithful ((hk b).trans (congrArg Subtype.val
      (C.equiv.apply_symm_apply ⟨R.j t, (R.kerP t).mp ht⟩)))
    refine ⟨b, fun v => hinj ?_⟩
    rw [map_mul, map_inv, map_inv, hact, hb]
    exact e v
  · intro h i
    obtain ⟨b, hb⟩ := h i
    refine ⟨k b, (R.kerP _).mpr (by rw [hk]; exact (C.equiv b).property), fun v => ?_⟩
    rw [Function.comp_apply, hb, map_mul, map_inv, map_inv, hact]

private theorem central_image (hc : CentralClassStatement)
    (hz : center L.toMatrixLGroup ≤ R.j.range) :
    ∃ H : Subgroup (R.AmbientClasses f), R.CentralImage f D s C H ∧
      ∀ a : W → R.T, IsCocycle L.toMatrixLGroup (R.j ∘ a) → R.localClass f a ∈ H := by
  obtain ⟨k, hk⟩ := R.coordinate_map C hz
  let m : centralCocycles D s →* R.AmbientClasses f :=
    (R.localClass f).comp (MonoidHom.mk' (fun z : centralCocycles D s => k ∘ z.val)
      (fun x y => funext fun w => map_mul k (x.val w) (y.val w)))
  have hm (z : centralCocycles D s) : m z = 1 ↔ LocallyTrivial f D s z :=
    R.local_boundary_iff f C k hk z
  have hker : centralBoundaries D s ≤ m.ker := by
    intro z hz'
    obtain ⟨b, hb⟩ := hz'
    refine (hm z).mpr fun i => ⟨b, fun v => ?_⟩
    exact (congrFun hb (f i v)).symm
  let loc : CentralH1 D s →* R.AmbientClasses f := QuotientGroup.lift _ m hker
  have hl (z : centralCocycles D s) (a : W → R.T)
      (ha : ∀ w, (C.equiv (z.val w)).val = R.j (a w)) :
      loc (centralClass D s z) = R.localClass f a := by
    change R.localClass f (k ∘ z.val) = _
    exact congrArg (R.localClass f) (funext fun w => R.faithful ((hk _).trans (ha w)))
  refine ⟨loc.range, ⟨loc, rfl, hl, hm, QuotientGroup.quotientKerEquivRange loc, fun _ => rfl⟩,
    fun a ha => ?_⟩
  obtain ⟨z, hz', _⟩ := ((hc D s).2.2 L.toMatrixLGroup C).1 (R.j ∘ a) |>.mp ha
  exact ⟨centralClass D s z, hl z a hz'⟩

end DescentChart

theorem descentLocalClass : DescentLocalClassStatement := by
  intro hc edges W _ _ L R _ ι V _ _ f D s C hz hd
  obtain ⟨H, hH, hin⟩ := R.central_image f C hc hz
  obtain ⟨_, _, he⟩ := (edges R f (1 : R.B →* R.B) (fun _ => rfl) hz hd).2
  refine ⟨H, hH, hin, fun p₂ hp => ?_⟩
  have hmem (z : R.Parameters) : p₂ z ∈ H := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R.liftedBoundaries z
    rw [show QuotientGroup.mk' R.liftedBoundaries x = R.parameter x from rfl, hp]
    exact hin _ (he x).2.2.2.1
  refine ⟨p₂.codRestrict H hmem, rfl, fun p e => MonoidHom.ext fun z => Subtype.ext ?_⟩
  exact DFunLike.congr_fun e z

end Langlands.Stabilization.Descent
