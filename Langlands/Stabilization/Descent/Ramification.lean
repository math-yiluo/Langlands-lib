import Langlands.Stabilization.Descent.SharpQuotient

/-! # The restriction of descent parameters to the auxiliary centre -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter

namespace InertiaDiagram.Sharp

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {R : DescentChart L} {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
    {P : InertiaCover L A C} {I : Type} [Group I] {f : I →* W}
    {D : InertiaDiagram R P f} (S : D.Sharp)

theorem equivariant (w : I) (z : S.Z) :
    S.d (S.action w z) = R.C.act₁ (f w) (S.d z) := by
  obtain ⟨x,y,rfl⟩ := S.generates z
  rw [map_mul, S.actH, S.actJ, map_mul, S.dh, S.dj, D.equivariant, R.actP,
    R.C.equivariant, map_mul S.d, S.dh, S.dj, map_mul]

variable (hun : ∀ w z, S.d z = 1 → S.action w z = z)

/-- The homomorphism on second entries induced by the coboundary. -/
def correction : R.B →* (I → S.Z) := by
  let s := Function.surjInv S.onto
  have hs : ∀ b, S.d (s b) = b := Function.surjInv_eq S.onto
  refine MonoidHom.mk' (fun b w => (s b)⁻¹ * S.action w (s b)) ?_
  intro b c
  funext w
  have he := hun w (s (b*c) / (s b * s c)) (by
    rw [map_div, map_mul, hs, hs, hs, div_self'])
  rw [map_div, map_mul, div_eq_div_iff_mul_eq_mul] at he
  change (s (b*c))⁻¹ * S.action w (s (b*c)) =
    ((s b)⁻¹ * S.action w (s b)) * ((s c)⁻¹ * S.action w (s c))
  rw [mul_mul_mul_comm, ← mul_inv, ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_eq_div_iff_mul_eq_mul, mul_comm _ (s (b*c))]
  exact he

theorem correction_apply (z : S.Z) (w : I) :
    S.correction hun (S.d z) w = z⁻¹ * S.action w z := by
  let y := Function.surjInv S.onto (S.d z)
  have hy : S.d y = S.d z := Function.surjInv_eq S.onto _
  have he := hun w (y / z) (by rw [map_div, hy, div_self'])
  rw [map_div, div_eq_div_iff_mul_eq_mul] at he
  change y⁻¹ * S.action w y = _
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_div_iff_mul_eq_mul, mul_comm _ y]
  exact he

/-- Eliminate the second entry of a pair using the coboundary of any lift. -/
def normalize : S.Classes →* (I → S.Z) :=
  QuotientGroup.lift _
    ((MonoidHom.fst (I → S.Z) R.B) / ((S.correction hun).comp (MonoidHom.snd _ _))) (by
      rintro _ ⟨z, rfl⟩
      apply MonoidHom.mem_ker.mpr
      apply div_eq_one.mpr
      exact funext fun w => (S.correction_apply hun z w).symm)

theorem normalize_mk (a : I → S.Z) (z : S.Z) (w : I) :
    S.normalize hun (QuotientGroup.mk' _ (a, S.d z)) w =
      a w / (z⁻¹ * S.action w z) := by
  change a w / S.correction hun (S.d z) w = _
  rw [S.correction_apply]

theorem normalize_bijective : Function.Bijective (S.normalize hun) := by
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, fun a => ⟨QuotientGroup.mk' _ (a,1), ?_⟩⟩
  · intro p hp
    obtain ⟨⟨a,b⟩, rfl⟩ := QuotientGroup.mk'_surjective _ p
    obtain ⟨z, rfl⟩ := S.onto b
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨z, Prod.ext ?_ rfl⟩
    funext w
    have he := congrFun hp w
    rw [S.normalize_mk] at he
    exact (div_eq_one.mp he).symm
  · change a / S.correction hun 1 = a
    rw [map_one, div_one]

end InertiaDiagram.Sharp

namespace DescentCharacterFibre.Edges

open Global GeometricCoefficients DescentFibre InertiaDiagram

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
    {R : DescentChart X.L} [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
    {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
    {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
    (E : Edges M σ) (v : Outside V) (Z : (M.localDiagram v).Sharp)
    (hun : ∀ w z, Z.d z = 1 → Z.action w z = z)

private def normalized := (Z.normalize hun).comp (Z.toSharp.comp (E.r v))

private theorem normalized_on (x : R.liftedCycles) (z : Z.Z) (hz : Z.d z = R.p x.val.2)
    (w : X.base.weilInertia v.val) : E.normalized v Z hun (R.parameter x) w =
      Z.h (R.q (x.val.1 (inertia X v w))) / (z⁻¹ * Z.action w z) := by
  rw [normalized, MonoidHom.comp_apply, MonoidHom.comp_apply, (E.formulas x).2.2 v,
    Z.toSharp_mk]
  change Z.normalize hun (QuotientGroup.mk' _ (_, R.p x.val.2)) w = _
  rw [← hz, Z.normalize_mk]
  rfl

private theorem normalized_central (p : R.Parameters) (w : X.base.weilInertia v.val) :
    Z.d (E.normalized v Z hun p w) = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R.liftedBoundaries p
  obtain ⟨z,hz⟩ := Z.onto (R.p x.val.2)
  have hx : R.C.IsCycle (R.project x.val) := x.property
  have he : R.C.d (R.q (x.val.1 (inertia X v w))) =
      (R.p x.val.2)⁻¹ * R.C.act₁ (inertia X v w) (R.p x.val.2) := hx.2.2 _
  rw [show QuotientGroup.mk' _ x = R.parameter x from rfl, E.normalized_on v Z hun x z hz,
    map_div, Z.dh, he, map_mul, map_inv, Z.equivariant, hz, div_self']

private theorem normalized_mul (p : R.Parameters) (w u : X.base.weilInertia v.val) :
    E.normalized v Z hun p (w * u) =
      E.normalized v Z hun p w * E.normalized v Z hun p u := by
  suffices E.normalized v Z hun p (w * u) =
      E.normalized v Z hun p w * Z.action w (E.normalized v Z hun p u) by
    rw [this, hun w _ (E.normalized_central v Z hun p u)]
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R.liftedBoundaries p
  obtain ⟨z,hz⟩ := Z.onto (R.p x.val.2)
  have hx : R.C.IsCycle (R.project x.val) := x.property
  have he : R.q (x.val.1 (inertia X v w * inertia X v u)) =
      R.q (x.val.1 (inertia X v w)) * R.C.act₀ (inertia X v w)
        (R.q (x.val.1 (inertia X v u))) := hx.2.1 _ _
  rw [show QuotientGroup.mk' _ x = R.parameter x from rfl, E.normalized_on v Z hun x z hz,
    E.normalized_on v Z hun x z hz, E.normalized_on v Z hun x z hz,
    map_mul (inertia X v), he, map_mul Z.h, map_div, Z.actH, map_mul (Z.action w),
    map_inv, map_mul Z.action, MulAut.mul_apply, ← mul_div_mul_comm,
    mul_assoc z⁻¹, ← mul_assoc (Z.action w z), mul_inv_cancel, one_mul]

/-- Restrict a descent parameter to inertia, as a homomorphism to the
auxiliary centre. -/
def ramification : R.Parameters →* (X.base.weilInertia v.val →* Z.d.ker) :=
  MonoidHom.mk' (fun p => MonoidHom.mk'
    (fun w => ⟨E.normalized v Z hun p w, E.normalized_central v Z hun p w⟩)
    (fun w u => Subtype.ext (E.normalized_mul v Z hun p w u))) (by
      intro p q
      exact MonoidHom.ext fun w =>
        Subtype.ext (congrFun (map_mul (E.normalized v Z hun) p q) w))

theorem ramification_on (x : R.liftedCycles) (z : Z.Z) (hz : Z.d z = R.p x.val.2)
    (w : X.base.weilInertia v.val) :
    (E.ramification v Z hun (R.parameter x) w).val =
      Z.h (R.q (x.val.1 (inertia X v w))) / (z⁻¹ * Z.action w z) :=
  E.normalized_on v Z hun x z hz w

theorem ramification_iff (p : R.Parameters) :
    E.r v p ∈ (E.φ v).range ↔ E.ramification v Z hun p = 1 := by
  rw [E.inertia_iff v Z, ← (Z.normalize_bijective hun).1.eq_iff, map_one]
  constructor
  · intro h
    exact MonoidHom.ext fun w => Subtype.ext (congrFun h w)
  · intro h
    exact funext fun w => congrArg Subtype.val (DFunLike.congr_fun h w)

end DescentCharacterFibre.Edges
end Langlands.Stabilization.Descent
