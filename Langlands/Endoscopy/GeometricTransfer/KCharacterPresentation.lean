import Langlands.Endoscopy.GeometricTransfer.KCharacterActions

/-! # Lifting anti-invariant characters to two-term cycles -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Principal Weighted SimultaneousTransfer RealCycles
local notation "Γ" => GaloisSide ℝ

variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup M]
  {D : Coordinates conjugation A B}

/-- Equivariant generators of the geometric character group in real coordinates. -/
structure Presentation (D : Coordinates conjugation A B) (M : Type) [CommGroup M] where
  source : Characters M
  r : M →* B
  onto : Function.Surjective r
  equivariant : ∀ x, r (source.τ x) = D.τ (r x)

namespace Presentation
variable (P : Presentation D M)

/-- The relations with their induced involution. -/
def relations : Characters P.r.ker where
  τ := (P.source.τ.comp P.r.ker.subtype).codRestrict P.r.ker (by
    intro x
    change P.r (P.source.τ x.val) = 1
    rw [P.equivariant, show P.r x.val = 1 from x.property, map_one])
  involutive x := Subtype.ext (P.source.involutive x.val)

theorem relation_eq (n : P.r.ker) : P.r.ker.subtype (P.relations.τ n) =
    P.source.τ (P.r.ker.subtype n) := rfl

/-- Restriction of geometric points to the relations. -/
def geometric : TorusComplex Γ (M →* ℂˣ) (P.r.ker →* ℂˣ) where
  act₀ := P.source.points
  act₁ := P.relations.points
  d := MonoidHom.mk' (fun a => a.comp P.r.ker.subtype) (fun _ _ => rfl)
  equivariant := P.relations.points_comp P.source _ P.relation_eq
  regular := IsLocallyConstant

/-- The dual inclusion complex with the inversion twist. -/
def dual : TorusComplex RealWeil P.r.ker M where
  act₀ := P.relations.twist
  act₁ := P.source.twist
  d := P.r.ker.subtype
  equivariant := P.relations.twist_map P.source _ P.relation_eq
  regular := IsLocallyConstant

def evaluations : Evaluations P.geometric P.dual where
  left := Characters.unitEvaluation
  right := Characters.unitEvaluation
  conj_left := P.source.adjoint
  conj_right := P.relations.adjoint
  adjoint _ _ := rfl

/-- Precompose points with the presentation map. -/
def inclusion : KernelTorusMap A P.geometric where
  incl := MonoidHom.mk' (fun a => (D.eval a).comp P.r) (by intro a b; rw [map_mul]; rfl)
  equivariant g a := by
    change (D.eval (g • a)).comp P.r = P.source.points g ((D.eval a).comp P.r)
    rcases galois_cases g with rfl | rfl
    · rw [one_smul, map_one]; rfl
    apply MonoidHom.ext
    intro m
    rw [MonoidHom.comp_apply, D.gal, P.source.points_apply, MonoidHom.comp_apply, P.equivariant]
  killed a := by
    apply MonoidHom.ext
    intro n
    change D.eval a (P.r n.val) = 1
    rw [show P.r n.val = 1 from n.property, map_one]
  regular _ hf := hf.comp _

theorem injective : Function.Injective P.inclusion.incl := by
  intro a b hab
  apply D.eval.injective
  apply MonoidHom.ext
  intro x
  obtain ⟨m, rfl⟩ := P.onto x
  exact DFunLike.congr_fun hab m

theorem range_inclusion : P.inclusion.incl.range = P.geometric.d.ker := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact P.inclusion.killed b
  · intro ha
    have eq (m n : M) (h : P.r m = P.r n) : a m = a n := by
      have ht : a (m / n) = 1 := DFunLike.congr_fun
        (show P.geometric.d a = 1 from ha) ⟨m / n, by rw [MonoidHom.mem_ker, map_div, h, div_self']⟩
      rwa [map_div, div_eq_one] at ht
    choose t ht using P.onto
    let f : B →* ℂˣ := MonoidHom.mk' (fun b => a (t b)) (by
      intro b c
      rw [← map_mul]
      exact eq _ _ (by rw [ht, map_mul, ht, ht]))
    refine ⟨D.eval.symm f, MonoidHom.ext fun m => ?_⟩
    change D.eval (D.eval.symm f) (P.r m) = a m
    rw [MulEquiv.apply_symm_apply]
    exact eq _ _ (ht (P.r m))

variable (x : D.anti) (m : M) (hm : P.r m = x.val)

include hm in
private theorem fixed (w : RealWeil) : P.r (P.source.twist w m) = P.r m := by
  rcases P.source.twist_cases w with h | h
  · rw [h]; rfl
  rw [h, P.source.twist_apply, map_inv, P.equivariant, hm, D.anti_eq, inv_inv]

/-- The coboundary of the lift lies in the relations. -/
def lift (hm : P.r m = x.val) : (RealWeil → P.r.ker) × M :=
  (fun w => ⟨m⁻¹ * P.source.twist w m, by
    change P.r (m⁻¹ * P.source.twist w m) = 1
    rw [map_mul, map_inv, P.fixed x m hm, inv_mul_cancel]⟩, m)

private theorem projection_lc : IsLocallyConstant MW.realWeilProjection := by
  let f : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
    FiniteDimensional.of_injective f.toLinearMap f.injective
  exact (IsLocallyConstant.iff_continuous _).mpr MW.realWeilProjection.continuous

theorem cycle : P.dual.IsCycle (P.lift x m hm) := by
  refine ⟨?_, fun w u => ?_, fun _ => rfl⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    refine (projection_lc.eventually_eq w).mono fun u hu => ?_
    apply Subtype.ext
    change m⁻¹ * P.source.twist u m = m⁻¹ * P.source.twist w m
    have he : P.source.twist u = P.source.twist w := by
      change MW.realWeilProjection.toMonoidHom u = MW.realWeilProjection.toMonoidHom w at hu
      simp only [Characters.twist, MonoidHom.comp_apply, hu]
    rw [he]
  · apply Subtype.ext
    let n := (P.lift x m hm).1 u
    change m⁻¹ * P.source.twist (w * u) m =
      m⁻¹ * P.source.twist w m * P.r.ker.subtype (P.relations.twist w n)
    rw [P.relations.twist_map P.source _ P.relation_eq]
    change _ = m⁻¹ * P.source.twist w m * P.source.twist w (m⁻¹ * P.source.twist u m)
    rw [map_mul, MulAut.mul_apply, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

theorem change_lift (m' : M) (hm' : P.r m' = x.val) :
    ∃ n, P.lift x m' hm' = P.lift x m hm * P.dual.boundary n := by
  let n : P.r.ker := ⟨m⁻¹ * m', by rw [MonoidHom.mem_ker, map_mul, map_inv, hm, hm', inv_mul_cancel]⟩
  refine ⟨n, Prod.ext (funext fun w => Subtype.ext ?_) ?_⟩
  · change m'⁻¹ * P.source.twist w m' = m⁻¹ * P.source.twist w m *
      (n.val⁻¹ * P.r.ker.subtype (P.relations.twist w n))
    rw [P.relations.twist_map P.source _ P.relation_eq]
    change _ = m⁻¹ * P.source.twist w m * ((m⁻¹ * m')⁻¹ * P.source.twist w (m⁻¹ * m'))
    rw [map_mul, map_inv, mul_inv, inv_inv, mul_mul_mul_comm m⁻¹,
      ← mul_assoc m⁻¹, inv_mul_cancel, one_mul, ← mul_assoc (P.source.twist w m),
      mul_inv_cancel, one_mul]
  · exact (mul_inv_cancel_left m m').symm

/-- The variation at any lift of the anti-invariant character. -/
def variation (hm : P.r m = x.val) : Variation A :=
  P.evaluations.variation P.inclusion _ (P.cycle x m hm)

theorem character : (P.variation x m hm).character = D.character x := by
  apply P.evaluations.character P.inclusion _ (P.cycle x m hm) D x
  intro a
  change Circle.toUnits (phase (D.eval a (P.r m))) = _
  rw [hm]

end Presentation
end Langlands.Endoscopy.GeometricTransfer.RealPhase
