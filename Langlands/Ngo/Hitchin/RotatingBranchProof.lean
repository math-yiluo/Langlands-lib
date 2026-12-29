import Langlands.Ngo.Hitchin.RotatingBranch
import Langlands.LocalField.TameLaurentCoordinates
import Langlands.LocalField.TameLaurentGenerator
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Langlands.Ngo.Hitchin.RotatingBranchDegree
import Langlands.Ngo.Hitchin.DiscLaurent

/-! # A tame stabilizer acts by rotation of a branch -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin
open Branch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

private theorem branch_laurent_range {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {H : CommGroupScheme X.left} {D : NeutralKernel.Support (X := X) H} {v₀ : D.bad}
    (d : D.Disc v₀) (U : X.left.Opens) (hu : (U : Set X.left).Nonempty) :
    Set.range (Spec.algebraMap (PowerSeries k) (LaurentSeries k) ≫ d.p) ⊆ (U : Set X.left) := by
  let a : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let q := (family X a).hom
  have : IsIso q := inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  have hv : ((q ⁻¹ᵁ U) : Set (family X a).left).Nonempty := by
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, rfl⟩ := q.surjective x
    exact ⟨y, hx⟩
  rintro _ ⟨w, rfl⟩
  exact d.d.laurent_mem (q ⁻¹ᵁ U) hv w

theorem rotatingBranch : RotatingBranchStatement.{u,v} := by
  intro disc k _ _ X Z _ _ _ _ p _ _ H D v₀ d y hy hpy G _ _ τ U _ hu trans I hI htame
  obtain ⟨F, _, _, _, _, _, hloc, m, hm, ho, hc, hmy⟩ := disc d p y hy hpy
  let R := PowerSeries k
  let K := LaurentSeries k
  let A := integralClosure R F
  let i := pullback.lift (Spec.algebraMap R A) m hm.symm
  have hi : i ≫ pullback.fst d.p p.left = Spec.algebraMap R A := pullback.lift_fst _ _ _
  have hi' : i ≫ pullback.snd d.p p.left = m := pullback.lift_snd _ _ _
  have hiy : (i ≫ pullback.snd d.p p.left) (IsLocalRing.closedPoint A) = y := by
    rwa [hi']
  have hU := branch_laurent_range d U hu
  have : Algebra.IsSeparable K F := Branch.separable p.left U d.p hU i hi
  let Ω := AlgebraicClosure K
  let α : F →ₐ[K] Ω := IsAlgClosed.lift
  let ρ := underlyingAction τ
  have : Smooth Z.hom := SmoothOfRelativeDimension.smooth 1 Z.hom
  have hp (g : G) : (ρ g).asIso.hom ≫ p.left = p.left := Over.w (τ g).asIso.hom
  have hb (g : G) : (ρ g).asIso.hom ≫ Z.hom = Z.hom := by
    rw [← Over.w p, ← Category.assoc, hp]
  have htr (β : F →ₐ[K] Ω) : ∃! g : G, point i β = point i α ≫ (ρ g).asIso.hom := by
    refine trans Ω _ _ ?_ ?_
    · rw [point_comp i hi, point_comp i hi]
    · rw [point_comp i hi]
      rintro _ ⟨x, rfl⟩
      exact hU ⟨Spec.algebraMap K Ω x, rfl⟩
  have hdeg := Branch.degree i hi Z.hom ρ hp hb y hy hiy I hI α htr
  let n := Module.finrank K F
  have hn : (n : k) ≠ 0 := by rwa [← show Nat.card I = n from hdeg]
  have : NeZero (n : k) := ⟨hn⟩
  have : NeZero n := .of_neZero_natCast k
  obtain ⟨c⟩ := coordinates k F hn
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  obtain ⟨z, rfl⟩ := hζ.isUnit (NeZero.ne _)
  obtain ⟨_, σ, hσ⟩ := generator c z hζ
  obtain ⟨g, hg⟩ := (htr (α.comp σ.toAlgHom)).exists
  have hgI : g ∈ I := (hI g).mpr <|
    (Branch.fixed_iff i hi Z.hom _ (hp g) (hb g) α y hy hiy).mpr ⟨_, hg⟩
  have he := Branch.extend i hi _ (hp g) α σ hg
  have hper := Branch.period i hi ρ g α σ he
  rw [hσ.1, ← hdeg] at hper
  obtain ⟨ho', hgen⟩ := Branch.generates I g hgI hper
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    c, z, σ, g⁻¹, hζ, hσ, ho'.trans hdeg, by rwa [ho'], ?_,
    hloc, m, hm, ho, hc, hmy, integers σ, fun _ => rfl, ?_⟩
  · intro a
    rw [← hgen]
    exact (hI a).symm
  · rw [inv_inv]
    rw [hi'] at he
    exact he

end Langlands.Ngo.Hitchin
