import Langlands.Endoscopy.Weighted.DiagramLieParameterProof

/-! # Inertia on the first centralizer and the two barred groups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection DiagramLieCoverLattice DiagramLieParameterProof
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace DiagramPinned

/-- Star action on rational cocharacters, using the left action. -/
def rationalStar (m : DiagramPinned F K) (σ : K ≃ₐ[F] K) :
    (ℚ ⊗[ℤ] m.datum.Y) →ₗ[ℚ] ℚ ⊗[ℤ] m.datum.Y :=
  (starHom m σ).coweightEquiv.symm.toLinearMap.baseChange ℚ

/-- Star action on the rational cocharacters of the connected centre. -/
def centralStar (m : DiagramPinned F K) (σ : K ≃ₐ[F] K) :
    DiagramCenter ℚ m.datum →ₗ[ℚ] DiagramCenter ℚ m.datum :=
  (diagramCenterAction m.datum (starHom m σ)).baseChange ℚ

variable (m : DiagramPinned F K) (σ : K ≃ₐ[F] K)

theorem rationalStar_eq_id : (∀ y, m.rationalStar σ y = y) ↔ (pinningStar m.pin σ).val = 1 := by
  constructor
  · intro h
    apply RootPairing.Equiv.coweightHom_injective
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    have hc : (starHom m σ).coweightEquiv.symm y = y := by
      apply m.datum.datum.flip.toPerfPair.injective
      apply LinearMap.ext
      intro χ
      have hp := congrArg (fun v => diagramToralPoint m.datum ℚ v χ) (h (1 ⊗ₜ[ℤ] y))
      simp only [rationalStar, LinearMap.baseChange_tmul, toral_tmul, one_mul] at hp
      exact Int.cast_injective (α := ℚ) hp
    rw [LinearEquiv.symm_apply_eq] at hc
    exact hc.symm
  · intro hs
    change starHom m σ = 1 at hs
    have he : (starHom m σ).coweightEquiv.symm.toLinearMap = LinearMap.id := by
      rw [hs]
      exact LinearMap.ext (one_cw_symm _)
    intro x
    rw [rationalStar, he, LinearMap.baseChange_id, LinearMap.id_apply]

theorem centralStar_eq_id (hs : (pinningStar m.pin σ).val = 1) :
    ∀ y, m.centralStar σ y = y := by
  change starHom m σ = 1 at hs
  have he : diagramCenterAction m.datum (starHom m σ) = LinearMap.id := by
    rw [hs]
    exact LinearMap.ext fun _ => Subtype.ext (one_cw_symm _ _)
  intro y
  rw [centralStar, he, LinearMap.baseChange_id, LinearMap.id_apply]

/-- Test the full action using a simply connected derived cover and the centre. -/
theorem star_blocks (a : DiagramPinned F K) (f : a.group ⟶ m.group)
    (e : a.datum.Y →ₗ[ℤ] m.datum.Y) (j : a.datum.I ≃ m.datum.I)
    (hc : IsDiagramLieCover a.pin m.pin f e j) (ha : DiagramSemisimple a.datum) :
    (pinningStar m.pin σ).val = 1 ↔
      (∀ x, a.rationalStar σ x = x) ∧ (∀ y, m.centralStar σ y = y) := by
  have hb := psi_bijective (K := ℚ) e j hc.roots hc.coroots ha.1
  have comm (x : ℚ ⊗[ℤ] a.datum.Y) (y : DiagramCenter ℚ m.datum) :
      m.rationalStar σ (psi e (x, y)) = psi e (a.rationalStar σ x, m.centralStar σ y) := by
    rw [LinearMap.coprod_apply, LinearMap.coprod_apply, map_add]
    exact congrArg₂ (· + ·)
      (baseChange_comm (f := (starHom m σ).coweightEquiv.symm.toLinearMap) (h := e)
        (k := (starHom a σ).coweightEquiv.symm.toLinearMap) (fun v => (hc.star σ v).symm) x)
      (baseChange_comm (f := (starHom m σ).coweightEquiv.symm.toLinearMap)
        (h := (centralLattice m.datum).subtype) (k := diagramCenterAction m.datum (starHom m σ))
        (fun _ => rfl) y)
  rw [← m.rationalStar_eq_id]
  constructor
  · intro h
    have he (x y) := hb.1 ((comm x y).symm.trans (h _))
    exact ⟨fun x => congrArg Prod.fst (he x 0), fun y => congrArg Prod.snd (he 0 y)⟩
  · rintro ⟨h₁, h₂⟩ v
    obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
    rw [comm, h₁, h₂]

end DiagramPinned

namespace DiagramLieData
variable {m a h b g : DiagramPinned F K} (L : DiagramLieData m a h b g)

include L in
/-- The action on the source centralizer is trivial exactly when the
barred endoscopic action and the barred ambient centre action are trivial. -/
theorem star_eq_one_iff (σ : K ≃ₐ[F] K) :
    (pinningStar m.pin σ).val = 1 ↔
      (pinningStar h.pin σ).val = 1 ∧ (∀ y, g.centralStar σ y = y) := by
  obtain ⟨⟨s, z⟩, ⟨hs, _⟩, _⟩ := (diagramCenters L.T L.P L.C L.first L.second ℚ).2.2
  have he := (diagramActions.{0,0} L.T L.P L.C L.first L.second (K ≃ₐ[F] K) (starHom a)
    (starHom b) (starHom m) (starHom h) (starHom g) (starHom_simple a) (starHom_simple b)
    L.transport).2 ℚ s z hs σ
  have ha (x) : s (a.rationalStar σ x) = b.rationalStar σ (s x) := he.1 x
  have hc (y) : z (m.centralStar σ y) = (h.centralStar σ (z y).1, g.centralStar σ (z y).2) := he.2 y
  rw [m.star_blocks σ a L.firstMap _ _ L.firstCover L.first,
    h.star_blocks σ b L.secondMap _ _ L.secondCover L.second]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hz (u v) : (h.centralStar σ u, g.centralStar σ v) = (u, v) := by
      obtain ⟨y, hy⟩ := z.surjective (u, v)
      have hh := hc y
      rw [h₂, hy] at hh
      exact hh.symm
    refine ⟨⟨?_, fun u => congrArg Prod.fst (hz u 0)⟩, fun v => congrArg Prod.snd (hz 0 v)⟩
    intro u
    obtain ⟨x, rfl⟩ := s.surjective u
    rw [← ha, h₁]
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    constructor
    · intro x
      apply s.injective
      rw [ha, h₁]
    · intro y
      apply z.injective
      rw [hc, h₂, h₃]

end DiagramLieData
end Langlands.Endoscopy.Weighted
