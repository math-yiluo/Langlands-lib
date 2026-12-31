import Langlands.Stabilization.Local.WeightedPadic.WallLaurentProjection
import Langlands.Stabilization.Local.WeightedPadic.AdjacentIntegral
import Langlands.Stabilization.Local.WeightedPadic.IntegralComparison
import Langlands.Stabilization.Local.WeightedPadic.ShiftedFraction

/-! # A single normal variable for adjacent standard operators -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v r

namespace RationalChambers
open Weighted
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a}
  {P Q : ↥(parabolics R a)} {v : a}
  {τ : TemperedOmega.{u} M} {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {m : RadicalMeasure (C.chart P) (C.chart Q)}
  {i : H →ₗ[ℂ] sections (C.chart P) e τ 0} {j : K →ₗ[ℂ] sections (C.chart Q) e τ 0}

private theorem eval_orbit {W : Type*} [AddCommGroup W] [Module ℂ W]
    (p : Λ →₀ W) (z : ComplexTwist Λ) (l : Wall.Tangent v) :
    laurent p (twistValues (z * ComplexTwist.unitary (C.shift l.val))) =
      Wall.orbit C.realize v p z l := by
  unfold laurent Finsupp.sum Wall.orbit
  refine Finset.sum_congr rfl fun y _ => ?_
  change (twistValues z y * phase y (C.shift l.val)) • p y = _
  rw [smul_smul, mul_comm, shift, phase_mk]
  rfl

private theorem integral_shift (hv : IsAdjacentAlong R a P.val Q.val v) (l : Wall.Tangent v)
    {z : ComplexTwist Λ} {T : H →L[ℂ] K}
    (ht : StandardIntegral (C.chart P) (C.chart Q) e τ m i j z T) :
    StandardIntegral (C.chart P) (C.chart Q) e τ m i j (z * ComplexTwist.unitary (C.shift l.val)) T := by
  intro x k'
  obtain ⟨f,hf,h⟩ := ht x k'
  refine ⟨f,?_,h⟩
  intro w b u k hh
  have he : twistValues (z * ComplexTwist.unitary (C.shift l.val)) (e ((twistedHeight M.α).height b)) =
      twistValues z (e ((twistedHeight M.α).height b)) := by
    change twistValues z _ * phase (e ((twistedHeight M.α).height b)) (C.shift l.val) = _
    rw [wall_phase hv (show l.val v = 0 from l.prop) b u k w k' hh, mul_one]
  simpa only [he] using hf w b u k hh

private theorem integral_eq (hj : Function.Injective j) {z : ComplexTwist Λ} {S T : H →L[ℂ] K}
    (hs : StandardIntegral (C.chart P) (C.chart Q) e τ m i j z S)
    (ht : StandardIntegral (C.chart P) (C.chart Q) e τ m i j z T) : S = T := by
  ext x
  apply hj
  apply Subtype.ext
  funext y
  have hQ : StandardIntegral.Factors (C.chart Q) := C.A.factor Q
  have hP : StandardIntegral.Factors (C.chart P) := C.A.factor P
  obtain ⟨b,u,k,rfl⟩ := hQ y
  rw [(j (S x)).prop.2, (j (T x)).prop.2]
  obtain ⟨f,hf,h⟩ := hs x k
  obtain ⟨g,hg,h'⟩ := ht x k
  have he : f = g := by
    funext t
    obtain ⟨w,rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective t
    obtain ⟨b',u',k',hfac⟩ := hP (w.val * k.val)
    rw [hf w b' u' k' hfac, hg w b' u' k' hfac]
  subst g
  rw [StandardIntegral.uniqueWeak h h']

private theorem project_at (hv : IsAdjacentAlong R a P.val Q.val v) (hj : Function.Injective j)
    {A : IntertwinerFraction Λ H K} (hA : A.Continues (C.chart P) (C.chart Q) e τ m i j)
    (x : Λ) (z : ComplexTwist Λ)
    (hz : z ∈ interior {w | ∃ T, StandardIntegral (C.chart P) (C.chart Q) e τ m i j w T})
    (hd : laurent (Wall.project C.realize v x A.den) (twistValues z) ≠ 0) {T : H →L[ℂ] K}
    (ht : StandardIntegral (C.chart P) (C.chart Q) e τ m i j z T) :
    laurent (Wall.project C.realize v x A.num) (twistValues z) =
      laurent (Wall.project C.realize v x A.den) (twistValues z) • T := by
  apply Wall.project_identity _ _ _ _ _ _ _ hd
  intro l
  rw [← eval_orbit (C := C), ← eval_orbit (C := C)]
  intro hn
  have hz' := ComplexTwist.interior_translate (u := ComplexTwist.unitary (C.shift l.val))
    (A := {w | ∃ T, StandardIntegral (C.chart P) (C.chart Q) e τ m i j w T})
    (B := {w | ∃ T, StandardIntegral (C.chart P) (C.chart Q) e τ m i j w T})
    (fun _ ⟨S,hs⟩ => ⟨S, integral_shift hv l hs⟩) hz
  have he := integral_eq hj (hA.2 _ hz' hn) (integral_shift hv l ht)
  rw [← he, IntertwinerFraction.value, smul_inv_smul₀ hn]

private theorem project_fraction [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (hl : FullLattice Λ) (hv : IsAdjacentAlong R a P.val Q.val v) (hj : Function.Injective j)
    {A : IntertwinerFraction Λ H K} (hA : A.Continues (C.chart P) (C.chart Q) e τ m i j)
    (x : Λ) {z₀ : ComplexTwist Λ}
    (hd : laurent (Wall.project C.realize v x A.den) (twistValues z₀) ≠ 0) :
    let D : IntertwinerFraction Λ H K :=
      ⟨Wall.project C.realize v x A.num, Wall.project C.realize v x A.den⟩
    D.Continues (C.chart P) (C.chart Q) e τ m i j ∧
    ∀ z : ComplexTwist Λ, laurent D.den (twistValues z) • laurent A.num (twistValues z) =
      laurent A.den (twistValues z) • laurent D.num (twistValues z) := by
  intro D
  let U := {w | ∃ T, StandardIntegral (C.chart P) (C.chart Q) e τ m i j w T}
  obtain ⟨z,hz,hn⟩ := hA.1
  have ho := isOpen_interior.mem_nhds (show z ∈ interior U from hz)
  have hc := (ComplexTwist.continuous_laurent A.den).continuousAt.eventually_ne hn
  obtain ⟨w,⟨hw,ha⟩,hb⟩ := ComplexTwist.exists_nearby hl D.den hd (inter_mem ho hc)
  constructor
  · refine ⟨⟨w,hw,hb⟩,?_⟩
    intro t ht hnt
    obtain ⟨T,hT⟩ := (show t ∈ U from interior_subset ht)
    have he : laurent D.num (twistValues t) = laurent D.den (twistValues t) • T :=
      project_at hv hj hA x t ht hnt hT
    rw [IntertwinerFraction.value, he, inv_smul_smul₀ hnt]
    exact hT
  · let f := fun z => laurent D.den (twistValues z) • laurent A.num (twistValues z) -
        laurent A.den (twistValues z) • laurent D.num (twistValues z)
    have he : ∀ᶠ t in 𝓝 w, f t = 0 := by
      filter_upwards [isOpen_interior.mem_nhds hw,
        (ComplexTwist.continuous_laurent A.den).continuousAt.eventually_ne ha,
        (ComplexTwist.continuous_laurent D.den).continuousAt.eventually_ne hb] with t ht hta htd
      have hval : laurent D.num (twistValues t) =
          laurent D.den (twistValues t) • A.value (twistValues t) :=
        project_at hv hj hA x t ht htd (hA.2 t ht hta)
      dsimp only [f]
      rw [hval, smul_comm (laurent A.den _), IntertwinerFraction.value,
        smul_inv_smul₀ hta, sub_self]
    intro t
    let : CompleteSpace (H →L[ℂ] K) := FiniteDimensional.complete ℂ _
    apply sub_eq_zero.mp
    refine ComplexTwist.eq_zero hl (f := f) ?_ he t
    intro curve hcurve
    exact ((ComplexTwist.differentiable_laurent D.den hcurve).smul
      (ComplexTwist.differentiable_laurent A.num hcurve)).sub
      ((ComplexTwist.differentiable_laurent A.den hcurve).smul
        (ComplexTwist.differentiable_laurent D.num hcurve))

end RationalChambers

theorem rankOneFraction : RankOneFractionStatement.{u,v,r} := by
  intro F _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C hl P Q v hv
  obtain ⟨g,hg⟩ := Wall.generator C.realize hl v
  refine ⟨g,hg,?_⟩
  intro τ m H K _ _ _ _ _ _ i j hj A hA z₀ h₀
  obtain ⟨x,hx⟩ := Wall.exists_project C.realize v A.den z₀ h₀
  obtain ⟨hd,he⟩ := RationalChambers.project_fraction hl hv hj hA x hx
  refine ⟨⟨Wall.project C.realize v x A.num, Wall.project C.realize v x A.den⟩,
    hd,hx,?_,he⟩
  intro y hy
  apply (hg y).mp
  rcases Finset.mem_union.mp hy with h|h
  · exact Wall.project_line C.realize v x A.num h
  · exact Wall.project_line C.realize v x A.den h

end Langlands.Stabilization.Local.WeightedPadic
