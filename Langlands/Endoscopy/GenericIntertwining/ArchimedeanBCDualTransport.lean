import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedImage
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexAdjointLevi
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTransport

/-! # Compatibility with the dual Tits representative in types B and C -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean Langlands.RealReductive ClassicalForm ClassicalTits
open ClassicalForm.PinnedBlocks ClassicalAdjoint
open SplitBC (Family points)
open scoped _root_.Matrix Classical

universe w
variable {n : ℕ} {c d : EvenOrthogonal.Cuts n} {B : BlockMap c d}
    (b : Family) {a : Signed n} (ha : BC.Corresponds B a) (t : d.ends → ℝ)

namespace ClassicalAdjoint

theorem bcLevel_fits (c : EvenOrthogonal.Cuts n) : Twist.split.Fits (BC.level b c) := by
  intro x
  ext i
  simp [BC.level, Signed.act, Signed.identity]

local notation "Z" => fun k => GL (Fin (size (BC.kind b) k)) ℂ

private theorem residual_mem {x : c.Blocks ℂ} {y : (Z) (n - c.last)}
    (h : bcDualMatrix b c (x, y) ∈ group (BC.kind b) n) :
    y ∈ group (BC.kind b) (n - c.last) := by
  obtain ⟨hf,hd⟩ := h (by cases b <;> decide)
  cases b
  · have hp := (SplitBC.LeviBlocks.leviHom_mem_points_iff (b := .oddSO) c x y).mp
      (ComplexClassical.mem_points_of .oddSO _ hf (fun _ => hd))
    exact RealLevi.bcInclusion_mem .sp ⟨y,hp⟩
  · rw [gram_odd_eq_sp] at hf
    have hp := (SplitBC.LeviBlocks.leviHom_mem_points_iff (b := .sp) c x y).mp
      (ComplexClassical.mem_points_of .sp _ hf (fun _ => hd))
    exact RealLevi.bcInclusion_mem .oddSO ⟨y,hp⟩

theorem bcDualMatrix_move (x : c.Blocks ℂ) {y : (Z) (n - c.last)}
    (hy : y ∈ group (BC.kind b) (n - c.last)) :
    dualLift (BC.kind b) a * bcDualMatrix b c (x,y) * (dualLift (BC.kind b) a)⁻¹ =
      bcDualMatrix b d (B.act (1 : ℂ ≃ₐ[ℂ] ℂ) (one_mul 1) x,
        rankParameter Z (congrArg (n - ·) ha.1) y) := by
  obtain ⟨hf,hd⟩ := hy (by cases b <;> decide)
  cases b
  · let Y : points .oddSO (n - c.last) ℂ :=
      ⟨y, ComplexClassical.mem_points_of .oddSO y hf (fun _ => hd)⟩
    have he := BC.ArchChart.conjugates (b := .oddSO) (isPositive_ofStar_complexMatrix _) ha x Y
    have hc {i j : ℕ} (h : i = j) (v : points .oddSO (n-i) ℂ) :
        (cast (congrArg (fun k => ↥(points .oddSO (n-k) ℂ)) h) v).val =
          rankParameter (fun k => GL (Fin (size (BC.kind .sp) k)) ℂ)
            (congrArg (n - ·) h) v.val := by subst j; rfl
    rw [← hc ha.1 Y]
    exact congrArg Subtype.val he
  · rw [gram_odd_eq_sp] at hf
    let Y : points .sp (n - c.last) ℂ :=
      ⟨y, ComplexClassical.mem_points_of .sp y hf (fun _ => hd)⟩
    have he := BC.ArchChart.conjugates (b := .sp) (isPositive_ofStar_complexMatrix _) ha x Y
    have hc {i j : ℕ} (h : i = j) (v : points .sp (n-i) ℂ) :
        (cast (congrArg (fun k => ↥(points .sp (n-k) ℂ)) h) v).val =
          rankParameter (fun k => GL (Fin (size (BC.kind .oddSO) k)) ℂ)
            (congrArg (n - ·) h) v.val := by subst j; rfl
    rw [← hc ha.1 Y]
    exact congrArg Subtype.val he

/-- Image in the dual standard representation of the scalar in each target GL block. -/
def bcTwistMatrix (r : ℝˣ) : (Z) n := bcDualMatrix b d (power d t r, 1)

theorem bcTwistMatrix_commute (r : ℝˣ) (x : d.Blocks ℂ) (y : (Z) (n - d.last)) :
    Commute (bcTwistMatrix b t r) (bcDualMatrix b d (x,y)) := by
  apply Commute.map
  exact Prod.ext (power_commute t r x).eq (by simp)

variable {G : Type} [Group G] [TopologicalSpace G] (r : G → ℝˣ)
    (Φ : Parameter (BC.level b c) .split (1 : G →ₜ* ℂˣ))
    (Ψ : Parameter (BC.level b d) .split (1 : G →ₜ* ℂˣ))

/-- Standard matrix transport followed by a constant target GL block conjugation
and the central twist in the target Levi. -/
def BCTransport (ha : BC.Corresponds B a) : Prop :=
  ∃ u : d.Blocks ℂ, ∀ g, Ψ.toFun g = bcTwistMatrix b t (r g) *
    (bcDualMatrix b d (u,1) *
      (Φ.transport (bcLevel_fits b c) (bcLevel_fits b d) (ha.relative b)).toFun g *
      (bcDualMatrix b d (u,1))⁻¹)

theorem bcTransport_of_blocks {x : G → c.Blocks ℂ} {x' : G → d.Blocks ℂ}
    {y : G → (Z) (n - c.last)} (hx : IsPinnedImage B r t x x')
    (hΦ : ∀ g, Φ.toFun g = bcDualMatrix b c (x g, y g))
    (hΨ : ∀ g, Ψ.toFun g =
      bcDualMatrix b d (x' g, rankParameter Z (congrArg (n - ·) ha.1) (y g))) :
    BCTransport b t r Φ Ψ ha := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨u, fun g => ?_⟩
  have hy := residual_mem b ((hΦ g) ▸ Φ.dual g : bcDualMatrix b c (x g, y g) ∈ _)
  rw [hΨ, hu, bcTwistMatrix, Parameter.transport_apply]
  dsimp only
  rw [hΦ, bcDualMatrix_move b ha _ hy,
    ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  apply congrArg (bcDualMatrix b d)
  exact Prod.ext rfl (by simp)

end ClassicalAdjoint

namespace RealLevi

theorem IsBCLeviParameter.pinned_transport {π : HilbertRepresentation.{0,w}
    (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup}
    (hu : π.IsUnitary)
    {Φ : ClassicalAdjoint.Parameter (BC.level b c) .split (1 : RealWeil →ₜ* ℂˣ)}
    (hΦ : IsBCLeviParameter b c π Φ) :
    ∃ Ψ, IsBCLeviParameter b d (pinnedBC b ha t π) Ψ ∧ Ψ.Bounded ∧
      BCTransport b t RealWeil.norm Φ Ψ ha := by
  obtain ⟨Ψ,hΨ,hb,φ,φ',ψ,hs,hx,hy⟩ := hΦ.pinned b ha t hu
  refine ⟨Ψ,hΨ,hb,bcTransport_of_blocks b ha t _ Φ Ψ
    (y := fun g => ψ g) (real_image B t hs) hx fun g => ?_⟩
  have hr {k l : ℕ} (h : k = l)
      (f : RealWeil →* GL (Fin (size (BC.kind b) k)) ℂ) :
      rankParameter (fun i => RealWeil →* GL (Fin (size (BC.kind b) i)) ℂ) h f g =
        rankParameter (fun i => GL (Fin (size (BC.kind b) i)) ℂ) h (f g) := by subst l; rfl
  rw [hy, hr]

end RealLevi

namespace ComplexClassical

theorem IsBCLeviParameter.pinned_transport {π : HilbertRepresentation.{0,w}
    (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup}
    (hu : π.IsUnitary) {Φ : ComplexWeil →* BCDualLevi c b} (hΦ : IsBCLeviParameter c b π Φ) :
    ∃ Ψ, ∃ hΨ : IsBCLeviParameter d b (pinnedBC b ha t π) Ψ, hΨ.adjoint.Bounded ∧
      BCTransport b t complexNorm hΦ.adjoint hΨ.adjoint ha := by
  obtain ⟨Ψ,hΨ,_,_,χ,ψ,rfl,rfl⟩ := hΦ.pinned b ha t hu
  refine ⟨_,hΨ,hΨ.adjoint_bounded,bcTransport_of_blocks b ha t _ _ _
    (y := fun z => bcStandardMap b (ψ z)) (complex_image B t χ)
    hΦ.adjoint_apply fun z => ?_⟩
  have hr {k l : ℕ} (h : k = l)
      (f : ComplexWeil →* points (dualFamily b) k ℂ) :
      bcStandardMap b (rankParameter (fun i => ComplexWeil →* points (dualFamily b) i ℂ) h f z) =
        rankParameter (fun i => GL (Fin (size (BC.kind b) i)) ℂ) h (bcStandardMap b (f z)) :=
    by subst l; rfl
  rw [hΨ.adjoint_apply, bcLeviWeil_residual, hr]
  rfl

end ComplexClassical

end Langlands.Endoscopy.GenericIntertwining
